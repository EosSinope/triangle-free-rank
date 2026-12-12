import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Admissible matrices, factorizations and the universal square-root bound

All ranks in this development are taken over the reals. The support condition
is stated with arbitrary indices, including repeated ones.
-/

open Matrix Finset
open scoped Classical
noncomputable section
namespace TriangleFreeRank

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Signed (t : ℝ) : Prop := t = 0 ∨ t = 1 ∨ t = -1

variable {n v r : ℕ}

/-- The real version of the support condition of MathOverflow 266531. -/
structure Admissible (A : Square n) : Prop where
  diag : ∀ i, A i i ≠ 0
  triangle : ∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k

/-- The more restrictive signed version, with diagonal entries equal to one. -/
structure SignedAdmissible (A : Square n) : Prop extends Admissible A where
  signed : ∀ i j, Signed (A i j)
  unit_diag : ∀ i, A i i = 1

lemma identity_admissible (n : ℕ) : SignedAdmissible (1 : Square n) := by
  constructor
  · constructor
    · simp
    · intro i j k h
      rw [mul_ne_zero_iff, mul_ne_zero_iff] at h
      exact ⟨by simpa [Matrix.one_apply] using h.1.1, by simpa [Matrix.one_apply] using h.1.2⟩
  · intro i j
    by_cases h : i = j <;> simp [Signed, Matrix.one_apply, h]
  · simp

-- Adapted to Square from the column-basis argument by @UlteriorAI in
-- https://github.com/lefttosolve2/open-math-agents/blob/5fb9bd2597ce2bdd08420d940b7f4fa659b0ad67/reductions/mo-266531.R1.lean
/-- Expand columns in a basis of the column space. -/
lemma rank_factor (A : Square n) :
    ∃ (X : Matrix (Fin n) (Fin A.rank) ℝ) (Y : Matrix (Fin A.rank) (Fin n) ℝ), A = X * Y := by
  let W := Submodule.span ℝ (Set.range A.col)
  let c (i : Fin n) : W := ⟨A.col i, Submodule.subset_span ⟨i, rfl⟩⟩
  let e := Module.finBasisOfFinrankEq ℝ W A.rank_eq_finrank_span_cols.symm
  refine ⟨fun i j => (e j : Fin n → ℝ) i, fun j i => e.repr (c i) j, ?_⟩
  ext i j
  have hh := congrArg (fun z : W => (z : Fin n → ℝ) i) (e.sum_repr (c j))
  change (c j).val i = ∑ t, (e t : Fin n → ℝ) i * e.repr (c j) t
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm] using hh.symm

/-- The entrywise product with the transpose is an invertible diagonal
matrix. Factoring it through pairs of coordinates gives the lower bound. -/
theorem rank_lower {A : Square n} (h : Admissible A) : n ≤ A.rank ^ 2 := by
  obtain ⟨X,Y,hf⟩ := rank_factor A
  let P := Fin A.rank × Fin A.rank
  let U : Matrix (Fin n) P ℝ := fun i z => X i z.1 * Y z.2 i
  let V : Matrix P (Fin n) ℝ := fun z j => Y z.1 j * X j z.2
  have ent (i j) : (U*V) i j = A i j * A j i := by
    conv_rhs => rw [hf, Matrix.mul_apply, Matrix.mul_apply]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [U,V]
    ring
  have inject : Function.Injective (U*V).mulVecLin := by
    intro x y he
    have act (i : Fin n) (z : Fin n → ℝ) : (U*V).mulVecLin z i = A i i * A i i * z i := by
      change ∑ j, (U*V) i j * z j = _
      rw [Finset.sum_eq_single i, ent]
      · intro j _ hji
        rw [ent]
        have hz : A i j * A j i = 0 := by
          by_contra hn
          exact hji (h.triangle _ _ _ (mul_ne_zero hn (h.diag i))).2
        rw [hz, zero_mul]
      · simp
    funext i
    exact mul_left_cancel₀ (mul_ne_zero (h.diag i) (h.diag i))
      ((act i x).symm.trans ((congrFun he i).trans (act i y)))
  calc
    n = (U*V).rank := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj inject, Module.finrank_pi, Fintype.card_fin]
    _ ≤ Fintype.card P := (rank_mul_le_left U V).trans U.rank_le_card_width
    _ = _ := by simp [P, sq]

/-- A signed input with a rank factorization of width r. -/
structure Seed (v r : ℕ) where
  H : Square v
  good : SignedAdmissible H
  X : Matrix (Fin v) (Fin r) ℝ
  Y : Matrix (Fin r) (Fin v) ℝ
  fact : H = X * Y
  hv : 1 < v
  hr : 1 < r

lemma seed_exists {A : Square v} (h : SignedAdmissible A) (hv : 1 < v) :
    Nonempty (Seed v A.rank) := by
  have hr : 1 < A.rank := by
    by_contra! h'
    have hle := (rank_lower h.toAdmissible).trans (Nat.pow_le_pow_left h' 2)
    omega
  obtain ⟨X,Y,hf⟩ := rank_factor A
  exact ⟨⟨A,h,X,Y,hf,hv,hr⟩⟩

lemma signed_mul {a b : ℝ} (ha : Signed a) (hb : Signed b) : Signed (a*b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [Signed]

lemma signed_prod {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, Signed (f i)) : Signed (∏ i, f i) := by
  exact Finset.prod_induction _ Signed (fun _ _ => signed_mul) (by simp [Signed])
    (fun i _ => h i)

end TriangleFreeRank
end
