import TriangleFreeRank.Basic

/-!
# An amplification construction for signed triangle-free matrices

This generalizes the four-cycle construction in Left to Solve PR 272058.
The tensor power of a seed is expanded into a sum of colored terms.
Each term has disjoint sets of sources and targets. We restrict it to
pairs of auxiliary points that agree under its own projection. The squared
radius in the label eliminates triangles with three different projections.
-/

open Matrix Finset
open scoped Classical
noncomputable section
namespace TriangleFreeRank

namespace Seed

variable {v r k d B : ℕ} (S : Seed v r)

private abbrev Word (v k : ℕ) := Fin k → Fin v
private abbrev Color (v k : ℕ) := Fin k × Fin v × Fin 2

/-- Split H - J into two rows per source letter. -/
private def coeff (a : Fin v) (e : Fin 2) (b : Fin v) : ℝ :=
  if a = b then 0 else
    if S.H a b = 1 then 0 else if e = 0 ∨ S.H a b = -1 then -1 else 0

private lemma split_row (a b : Fin v) :
    (∑ e, S.coeff a e b) = S.H a b - 1 := by
  by_cases hab : a = b
  · simp [hab, coeff, S.good.unit_diag]
  rcases S.good.signed a b with h | h | h <;> norm_num [Fin.sum_univ_two, coeff, hab, h]

private lemma cycle_triangle (a b c : Fin v)
    (ab : S.H a b ≠ 0) (bc : S.H b c ≠ 0) (ca : S.H c a ≠ 0) : a = b ∧ b = c :=
  S.good.triangle _ _ _ (mul_ne_zero (mul_ne_zero ab bc) ca)

/-- Only the coordinates strictly before q contribute. -/
private def pref (q : ℕ) (s t : Word v k) : ℝ :=
  ∏ i : Fin k, if i.val < q then S.H (s i) (t i) else 1

private lemma pref_step (q : Fin k) (s t : Word v k) :
    S.pref (q.val + 1) s t = S.pref q.val s t * S.H (s q) (t q) := by
  have h : (∏ i : Fin k, if i = q then S.H (s q) (t q) else 1) = S.H (s q) (t q) := by
    simp
  unfold pref
  conv_rhs => rhs; rw [← h]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : i = q
  · subst i
    simp
  · have hh : i.val < q.val + 1 ↔ i.val < q.val := by omega
    simp [e, hh]

/-- Row-split terms in a telescoping expansion. A color cannot occur
on consecutive steps, because its source and target sets are disjoint. -/
private def piece (c : Color v k) (s t : Word v k) : ℝ :=
  S.pref c.1.val s t * (if s c.1 = c.2.1 then 1 else 0) * S.coeff c.2.1 c.2.2 (t c.1)

private lemma no_repeat {c : Color v k} {s t u : Word v k}
    (h : S.piece c s t ≠ 0) (h' : S.piece c t u ≠ 0) : False := by
  by_cases ht : t c.1 = c.2.1
  · simp [piece, ht, coeff] at h
  · simp [piece, ht] at h'

private lemma telescope (s t : Word v k) :
    1 + ∑ c, S.piece c s t = ∏ i, S.H (s i) (t i) := by
  have one (q : Fin k) :
      ∑ a : Fin v × Fin 2, S.piece (q,a) s t = S.pref (q.val + 1) s t - S.pref q.val s t := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (s q), S.pref_step]
    · simp only [piece, if_true, mul_one, ← Finset.mul_sum, S.split_row, mul_sub]
    · intro b _ h
      simp [piece, Ne.symm h]
    · simp
  have h : (∑ c, S.piece c s t) = S.pref k s t - S.pref 0 s t := by
    rw [Fintype.sum_prod_type, ← Finset.sum_range_sub (fun n => S.pref n s t)]
    rw [← Fin.sum_univ_eq_sum_range (fun n => S.pref (n+1) s t - S.pref n s t)]
    exact Finset.sum_congr rfl (fun q _ => one q)
  rw [h]
  simp [pref]

private abbrev Point (d B : ℕ) := (Fin d → Fin B) × (Fin d → Fin B)
private abbrev Label (v d B k : ℕ) :=
  Fin (d * B^2 + 1) × (Fin d → Fin ((k*(v*2)+1)*B))

private def slope (c : Color v k) := ((Fintype.equivFin (Color v k)) c).val

private lemma slope_inj : Function.Injective (slope (v := v) (k := k)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

private def radius (p : Point d B) := ∑ i, (p.2 i).val ^ 2

/-- A label records a squared radius as well as a vector projection. -/
private def label (c : Color v k) (p : Point d B) : Label v d B k :=
  (⟨radius p, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _i : Fin d, B^2 :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (p.2 i).isLt.le 2)
      _ = _ := by simp⟩,
   fun i => ⟨(p.1 i).val + slope c * (p.2 i).val, by
     have hc : slope c ≤ k*(v*2) := by
       exact ((Fintype.equivFin (Color v k)) c).isLt.le.trans (by simp [Color])
     have hm := Nat.mul_le_mul hc (p.2 i).isLt.le
     rw [Nat.add_mul, one_mul]
     omega⟩)

private def yy (p : Point d B) (i : Fin d) : ℤ := (p.2 i).val
private def xx (p : Point d B) (i : Fin d) : ℤ := (p.1 i).val

private lemma label_rad {a : Color v k} {p q : Point d B} (h : label a p = label a q) :
    (∑ i, yy p i ^ 2) = ∑ i, yy q i ^ 2 := by
  have he : radius p = radius q := congrArg (fun z => z.1.val) h
  unfold radius at he
  unfold yy
  exact_mod_cast he

private lemma label_lin {a : Color v k} {p q : Point d B} (h : label a p = label a q)
    (i : Fin d) :
    xx p i + (slope a : ℤ) * yy p i = xx q i + (slope a : ℤ) * yy q i := by
  have he : (p.1 i).val + slope a * (p.2 i).val =
      (q.1 i).val + slope a * (q.2 i).val := congrArg (fun z => (z.2 i).val) h
  unfold xx yy
  exact_mod_cast he

private lemma point_eq {a : Color v k} {p q : Point d B} (h : label a p = label a q)
    (hy : ∀ i, yy p i = yy q i) : p = q := by
  apply Prod.ext
  · funext i
    have e := label_lin h i
    rw [hy i] at e
    have hx := add_right_cancel e
    exact Fin.ext (Int.ofNat_injective hx)
  · funext i
    exact Fin.ext (Int.ofNat_injective (hy i))

private lemma two_labels {a b : Color v k} {p q : Point d B}
    (ha : label a p = label a q) (hb : label b p = label b q) (hne : a ≠ b) : p = q := by
  apply point_eq ha
  intro i
  have hn : (slope a : ℤ) ≠ slope b := by exact_mod_cast slope_inj.ne hne
  have hz : ((slope a : ℤ) - slope b) * (yy p i - yy q i) = 0 := by
    linear_combination label_lin ha i - label_lin hb i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn))

/-- Three collinear vectors of the same norm cannot be distinct.
The identity is used over ℤ so there is no rounding or division. -/
private lemma sphere {f g h : Fin d → ℤ} {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (fg : (∑ i, f i ^ 2) = ∑ i, g i ^ 2)
    (gh : (∑ i, g i ^ 2) = ∑ i, h i ^ 2)
    (lin : ∀ i, u * f i + v * g i = (u+v) * h i) :
    ∀ i, f i = g i := by
  have hz : (u*v) * (∑ i, (f i - g i)^2) = 0 := by
    calc
      _ = (u+v)*u * (∑ i, f i ^ 2) + (u+v)*v * (∑ i, g i ^ 2) -
            (u+v)^2 * (∑ i, h i ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          linear_combination -(u*f i + v*g i + (u+v)*h i) * lin i
      _ = 0 := by rw [fg, gh]; ring
  have hs := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hu hv)
  intro i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j - g j))).mp hs i
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

private lemma rainbow {a b c : Color v k} {p q r : Point d B}
    (ha : label a p = label a q) (hb : label b q = label b r) (hc : label c r = label c p)
    (hac : a ≠ c) (hba : b ≠ a) : p = q := by
  have hn : (slope a : ℤ) ≠ slope c := by exact_mod_cast slope_inj.ne hac
  have hm : (slope b : ℤ) ≠ slope a := by exact_mod_cast slope_inj.ne hba
  apply point_eq ha
  apply sphere (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hm) (label_rad ha) (label_rad hb)
  intro i
  linear_combination label_lin ha i + label_lin hb i + label_lin hc i

private abbrev Vertex (v d B k : ℕ) := Word v k × Point d B

/-- On equal points this is the tensor power of the seed.
Between distinct points we keep only terms whose labels coincide. -/
private def mat (d B k : ℕ) : Matrix (Vertex v d B k) (Vertex v d B k) ℝ :=
  fun x y => (if x.2 = y.2 then 1 else 0) +
    ∑ c : Color v k, S.piece c x.1 y.1 * (if label c x.2 = label c y.2 then 1 else 0)

private lemma same_point {x y : Vertex v d B k} (h : x.2 = y.2) :
    S.mat d B k x y = ∏ i, S.H (x.1 i) (y.1 i) := by
  simpa only [mat, h, if_true, mul_one] using S.telescope x.1 y.1

private lemma diag (x : Vertex v d B k) : S.mat d B k x x = 1 := by
  rw [S.same_point rfl]
  simp [S.good.unit_diag]

private lemma colored {x y : Vertex v d B k} (h : S.mat d B k x y ≠ 0) (hne : x.2 ≠ y.2) :
    ∃ c : Color v k, S.piece c x.1 y.1 ≠ 0 ∧ label c x.2 = label c y.2 := by
  simp only [mat, if_neg hne, zero_add] at h
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hc
  refine ⟨c, h₁, ?_⟩
  by_contra hn
  simp [hn] at h₂

private lemma backtrack {x y z : Vertex v d B k} (h : S.mat d B k x y ≠ 0)
    (g : S.mat d B k y z ≠ 0) (e : z.2 = x.2) : x.2 = y.2 := by
  by_contra hn
  obtain ⟨a, ha, ea⟩ := S.colored h hn
  obtain ⟨b, hb, eb⟩ := S.colored g (by rw [e]; exact Ne.symm hn)
  rw [e] at eb
  apply hn
  apply two_labels ea eb.symm
  rintro rfl
  exact S.no_repeat ha hb

private lemma triangle (x y z : Vertex v d B k)
    (h : S.mat d B k x y * S.mat d B k y z * S.mat d B k z x ≠ 0) : x = y ∧ y = z := by
  obtain ⟨⟨hxy, hyz⟩, hzx⟩ := (mul_ne_zero_iff.trans (and_congr_left'
    mul_ne_zero_iff)).mp h
  have ep : x.2 = y.2 := by
    by_contra hn
    have hne : y.2 ≠ z.2 := by
      intro e
      exact hn ((S.backtrack hzx hxy e).symm.trans e.symm)
    have hne' : z.2 ≠ x.2 := fun e => hn (S.backtrack hxy hyz e)
    obtain ⟨a, ha, ea⟩ := S.colored hxy hn
    obtain ⟨b, hb, eb⟩ := S.colored hyz hne
    obtain ⟨c, hc, ec⟩ := S.colored hzx hne'
    apply hn
    apply rainbow ea eb ec
    · rintro rfl
      exact S.no_repeat hc ha
    · rintro rfl
      exact S.no_repeat ha hb
  have eq := S.backtrack hyz hzx ep
  rw [S.same_point ep] at hxy
  rw [S.same_point eq] at hyz
  rw [S.same_point (ep.trans eq).symm] at hzx
  have steps (i : Fin k) := S.cycle_triangle (x.1 i) (y.1 i) (z.1 i)
    (Finset.prod_ne_zero_iff.mp hxy i (Finset.mem_univ _))
    (Finset.prod_ne_zero_iff.mp hyz i (Finset.mem_univ _))
    (Finset.prod_ne_zero_iff.mp hzx i (Finset.mem_univ _))
  exact ⟨Prod.ext (funext fun i => (steps i).1) ep, Prod.ext (funext fun i => (steps i).2) eq⟩

private lemma signed_piece (c : Color v k) (s t : Word v k) : Signed (S.piece c s t) := by
  apply signed_mul
  · apply signed_mul
    · apply signed_prod
      intro i
      split_ifs
      · exact S.good.signed _ _
      · simp [Signed]
    · split_ifs <;> simp [Signed]
  · unfold coeff
    split_ifs <;> simp [Signed]

/-- At distinct points at most one color contributes, so the lifted matrix
retains the entry restriction in the first version of the question. -/
private lemma signed_mat (x y : Vertex v d B k) : Signed (S.mat d B k x y) := by
  by_cases e : x.2 = y.2
  · rw [S.same_point e]
    exact signed_prod _ (fun i => S.good.signed _ _)
  by_cases hz : S.mat d B k x y = 0
  · exact Or.inl hz
  obtain ⟨a, _, ha⟩ := S.colored hz e
  simp only [mat, if_neg e, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [if_pos ha, mul_one]
    exact S.signed_piece _ _ _
  · intro b _ hba
    have ne : label b x.2 ≠ label b y.2 := fun hb => e (two_labels hb ha hba)
    simp [ne]
  · simp

private abbrev BasisWord (r k : ℕ) := Fin k → Fin r

private def leftAtom (q : ℕ) (i : Fin k) (s : Word v k) (j : Fin r) : ℝ :=
  if i.val < q then S.X (s i) j else if j = ⟨0, Nat.zero_lt_of_lt S.hr⟩ then 1 else 0

private def rightAtom (q : ℕ) (i : Fin k) (t : Word v k) (j : Fin r) : ℝ :=
  if i.val < q then S.Y j (t i) else 1

private def leftPref (q : ℕ) (s : Word v k) (w : BasisWord r k) : ℝ :=
  ∏ i, S.leftAtom q i s (w i)

private def rightPref (q : ℕ) (t : Word v k) (w : BasisWord r k) : ℝ :=
  ∏ i, S.rightAtom q i t (w i)

private lemma cycle_factor (a b : Fin v) :
    (∑ j, S.X a j * S.Y j b) = S.H a b := by
  conv_rhs => rw [S.fact, Matrix.mul_apply]

private lemma pref_factor (q : ℕ) (s t : Word v k) :
    (∑ w, S.leftPref q s w * S.rightPref q t w) = S.pref q s t := by
  simp only [leftPref, rightPref, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin r) => S.leftAtom q i s j * S.rightAtom q i t j)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i.val < q
  · simpa only [leftAtom, rightAtom, if_pos h] using S.cycle_factor (s i) (t i)
  · simp [leftAtom, rightAtom, h]

/-- Factor the matrix through one slot per point, and one slot per
triple of a color, a basis word and a label. -/
private abbrev Slot (v r d B k : ℕ) :=
  Point d B ⊕ (Color v k × BasisWord r k × Label v d B k)

private def leftMat (d B k : ℕ) : Matrix (Vertex v d B k) (Slot v r d B k) ℝ :=
  fun x z => match z with
  | .inl p => if x.2 = p then 1 else 0
  | .inr (c,w,l) => (S.leftPref c.1.val x.1 w * (if x.1 c.1 = c.2.1 then 1 else 0)) *
      (if label c x.2 = l then 1 else 0)

private def rightMat (d B k : ℕ) : Matrix (Slot v r d B k) (Vertex v d B k) ℝ :=
  fun z y => match z with
  | .inl p => if p = y.2 then 1 else 0
  | .inr (c,w,l) => (S.rightPref c.1.val y.1 w * S.coeff c.2.1 c.2.2 (y.1 c.1)) *
      (if l = label c y.2 then 1 else 0)

private lemma block_factor (x y : Vertex v d B k) (c : Color v k) :
    (∑ z : BasisWord r k × Label v d B k,
      S.leftMat d B k x (.inr (c,z)) * S.rightMat d B k (.inr (c,z)) y) =
      S.piece c x.1 y.1 * (if label c x.2 = label c y.2 then 1 else 0) := by
  rw [Fintype.sum_prod_type, piece, ← S.pref_factor]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (label c x.2)]
  · simp only [leftMat, rightMat, if_true]
    ring
  · intro l _ hl
    simp [leftMat, Ne.symm hl]
  · simp

private lemma factor (d B k : ℕ) : S.mat d B k = S.leftMat d B k * S.rightMat d B k := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Color v k)]
  simp only [S.block_factor, mat]
  congr 1
  rw [Finset.sum_eq_single x.2]
  · simp [leftMat, rightMat]
  · intro p _ hp
    simp [leftMat, Ne.symm hp]
  · simp

private lemma rank_bound (d B k : ℕ) :
    (S.mat d B k).rank ≤ Fintype.card (Slot v r d B k) := by
  rw [S.factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

private lemma slot_card (v r d B k : ℕ) :
    Fintype.card (Slot v r d B k) =
    B^d * B^d + k*(v*2) * (r^k * ((d*B^2+1) * ((k*(v*2)+1)*B)^d)) := by
  simp only [Slot, Point, Color, BasisWord, Label, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]

private lemma vertex_card (v d B k : ℕ) :
    Fintype.card (Vertex v d B k) = v^k * (B^d * B^d) := by
  simp only [Vertex, Word, Point, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

include S in
/-- The order and rank bound for the lift, valid for any signed seed. -/
theorem lift (d B k : ℕ) :
    ∃ A : Square (v^k * (B^d * B^d)), SignedAdmissible A ∧
      A.rank ≤ B^d * B^d + k*(v*2) * (r^k * ((d*B^2+1) * ((k*(v*2)+1)*B)^d)) := by
  let e := (Fintype.equivFinOfCardEq (vertex_card v d B k)).symm
  refine ⟨(S.mat d B k).submatrix e e, ?_, ?_⟩
  · refine ⟨⟨fun i => ?_, ?_⟩, fun i j => S.signed_mat (e i) (e j), fun i => S.diag (e i)⟩
    · change S.mat d B k (e i) (e i) ≠ 0
      rw [S.diag]
      exact one_ne_zero
    · intro i j l h
      obtain ⟨eq₁, eq₂⟩ := S.triangle (e i) (e j) (e l) h
      exact ⟨e.injective eq₁, e.injective eq₂⟩
  · rw [← slot_card v r d B k]
    exact (Matrix.rank_submatrix_le _ _ _).trans (S.rank_bound d B k)

include S in
/-- Fill gaps between powers by restricting to a principal submatrix. -/
theorem restrict_power {n : ℕ} (h : n ≤ v^k) :
    ∃ A : Square n, SignedAdmissible A ∧ A.rank ≤ r^k := by
  let eqv : Fin (v^k) ≃ Word v k := (Fintype.equivFinOfCardEq (by simp [Word])).symm
  let e : Fin n → Word v k := fun i => eqv (Fin.castLE h i)
  have he : Function.Injective e := by
    intro i j eq
    unfold e at eq
    exact Fin.ext (congrArg (fun z : Fin (v^k) => z.val) (eqv.injective eq))
  let A : Square n := fun i j => ∏ a, S.H (e i a) (e j a)
  have hd (i) : A i i = 1 := by simp [A, S.good.unit_diag]
  refine ⟨A, ⟨⟨fun i => (hd i).symm ▸ one_ne_zero, ?_⟩, ?_, hd⟩, ?_⟩
  · intro i j l hn
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (mul_ne_zero_iff.trans (and_congr_left' mul_ne_zero_iff)).mp hn
    have sep (a : Fin k) := S.cycle_triangle (e i a) (e j a) (e l a)
      (Finset.prod_ne_zero_iff.mp h₁ a (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mp h₂ a (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mp h₃ a (Finset.mem_univ _))
    exact ⟨he (funext fun a => (sep a).1), he (funext fun a => (sep a).2)⟩
  · exact fun i j => signed_prod _ (fun a => S.good.signed _ _)
  · let U : Matrix (Fin n) (BasisWord r k) ℝ := fun i w => S.leftPref k (e i) w
    let V : Matrix (BasisWord r k) (Fin n) ℝ := fun w j => S.rightPref k (e j) w
    have eq : A = U * V := by
      ext i j
      rw [Matrix.mul_apply]
      simpa only [A, U, V, pref, Fin.isLt, if_true] using
        (S.pref_factor k (e i) (e j)).symm
    rw [eq]
    exact (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans (by simp [BasisWord]))

end Seed

end TriangleFreeRank
end
