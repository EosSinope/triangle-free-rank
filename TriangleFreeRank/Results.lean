import TriangleFreeRank.Efficiency
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sharp exponent for the minimum rank of a triangle-free matrix

The main theorems are `signed_limit`, `real_limit`, `signed_asymptotic` and
`real_asymptotic`. They concern all positive sizes tending to infinity. See also
`eventual_counterexamples` for the direct consequence for the proposed bound.
-/

open Filter
open scoped Topology
open Matrix Finset
open scoped Classical
noncomputable section
namespace TriangleFreeRank

open Real

/-- Least rank among signed real matrices in the original problem. -/
def signedMin (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ A : Square n, SignedAdmissible A ∧ A.rank = r}

/-- Least rank allowing arbitrary real entries and nonzero diagonal. -/
def realMin (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ A : Square n, Admissible A ∧ A.rank = r}

theorem signedMin_spec (n : ℕ) :
    ∃ A : Square n, SignedAdmissible A ∧ A.rank = signedMin n :=
  Nat.sInf_mem (s := {r : ℕ | ∃ A : Square n, SignedAdmissible A ∧ A.rank = r})
    ⟨_, 1, identity_admissible n, rfl⟩

theorem realMin_spec (n : ℕ) :
    ∃ A : Square n, Admissible A ∧ A.rank = realMin n :=
  Nat.sInf_mem (s := {r : ℕ | ∃ A : Square n, Admissible A ∧ A.rank = r})
    ⟨_, 1, (identity_admissible n).toAdmissible, rfl⟩

theorem realMin_lower (n : ℕ) : n ≤ realMin n ^ 2 := by
  obtain ⟨A,hA,h⟩ := realMin_spec n
  rw [← h]
  exact rank_lower hA

theorem realMin_le_signedMin (n : ℕ) : realMin n ≤ signedMin n := by
  obtain ⟨A,hA,h⟩ := signedMin_spec n
  exact Nat.sInf_le (s := {r : ℕ | ∃ A : Square n, Admissible A ∧ A.rank = r})
    ⟨A,hA.toAdmissible,h⟩

private lemma min_pos {n x : ℕ} (hn : 1 < n) (h : realMin n ≤ x) : 0 < x := by
  have hh := (realMin_lower n).trans (Nat.pow_le_pow_left h 2)
  by_contra! hz
  have hx : x = 0 := by omega
  rw [hx] at hh
  omega

/-- Tensor powers of one sufficiently efficient seed work at every size,
with a fixed additive cost on the logarithmic scale. -/
theorem signed_upper {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, ∀ n : ℕ, 1 < n → log (signedMin n) ≤ a * log n + C := by
  obtain ⟨v,r,⟨S⟩,h⟩ := efficient_seed ha
  have hv := S.hv
  have ha₀ : 0 < a := by linarith
  refine ⟨log r, fun n hn => ?_⟩
  let k := Nat.log v n
  have hk : v^k ≤ n := Nat.pow_log_le_self _ (by omega)
  obtain ⟨A,hA,hR⟩ := S.restrict_power (Nat.lt_pow_succ_log_self hv n).le
  have hmin : signedMin n ≤ A.rank :=
    Nat.sInf_le (s := {t : ℕ | ∃ M : Square n, SignedAdmissible M ∧ M.rank = t}) ⟨A,hA,rfl⟩
  have hvn := log_mono_nat (by positivity) hk
  rw [log_pow_nat] at hvn
  calc
    _ ≤ log ((r^(k+1) : ℕ) : ℝ) :=
      log_mono_nat (min_pos hn (realMin_le_signedMin n)) (hmin.trans hR)
    _ = (k:ℝ) * log r + log r := by rw [log_pow_nat, Nat.cast_add, Nat.cast_one]; ring
    _ ≤ a * log n + log r := by
      linarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k : 0 ≤ (k:ℝ)),
                     mul_le_mul_of_nonneg_left hvn ha₀.le]

private lemma exponent_limit (f : ℕ → ℕ)
    (lo : ∀ n, realMin n ≤ f n) (hi : ∀ n, f n ≤ signedMin n) :
    Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 (1/2 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := signed_upper (a := 1/2 + ε/2) (by linarith)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), ht.eventually (eventually_gt_atTop (C/(ε/2)))]
    with n hn hlarge
  have hn' := log_pos_nat hn
  have hsm : C < log n * (ε/2) := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hlarge
  have hlow := log_mono_nat (show 0 < n by omega)
    ((realMin_lower n).trans (Nat.pow_le_pow_left (lo n) 2))
  rw [log_pow_nat, Nat.cast_ofNat] at hlow
  have hu := (log_mono_nat (min_pos hn (lo n)) (hi n)).trans (hC n hn)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hb : (1:ℝ)/2 ≤ log (f n) / log n := (le_div_iff₀ hn').mpr (by linarith)
    linarith
  · have hb : log (f n) / log n < 1/2 + ε := (div_lt_iff₀ hn').mpr (by linarith)
    linarith

theorem signed_limit :
    Tendsto (fun n : ℕ => log (signedMin n) / log n) atTop (𝓝 (1/2 : ℝ)) :=
  exponent_limit signedMin realMin_le_signedMin (fun _ => le_rfl)

theorem real_limit :
    Tendsto (fun n : ℕ => log (realMin n) / log n) atTop (𝓝 (1/2 : ℝ)) :=
  exponent_limit realMin (fun _ => le_rfl) realMin_le_signedMin

/-- Literal meaning of f(n) = n^(1/2 + o(1)). -/
def HalfExponent (f : ℕ → ℕ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, (f n : ℝ) = (n : ℝ) ^ ((1:ℝ)/2 + e n)

private lemma as_power {f : ℕ → ℕ} (lo : ∀ n, realMin n ≤ f n)
    (h : Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 (1/2 : ℝ))) :
    HalfExponent f := by
  refine ⟨fun n => log (f n) / log n - 1/2, ?_, ?_⟩
  · simpa only [sub_self] using h.sub (tendsto_const_nhds (x := (1:ℝ)/2))
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hl := log_pos_nat hn
    have hp := min_pos hn (lo n)
    rw [add_sub_cancel, Real.rpow_def_of_pos (by positivity), mul_div_cancel₀ _ hl.ne',
        Real.exp_log (by positivity)]

theorem signed_asymptotic : HalfExponent signedMin :=
  as_power realMin_le_signedMin signed_limit

theorem real_asymptotic : HalfExponent realMin :=
  as_power (fun _ => le_rfl) real_limit

/-- For every sufficiently large order there is a signed counterexample
to the proposed inequality in MathOverflow 266531. -/
theorem eventual_counterexamples :
    ∀ᶠ n : ℕ in atTop, ∃ A : Square n, SignedAdmissible A ∧ A.rank ^ 3 < n ^ 2 := by
  have he := signed_limit.eventually
    (gt_mem_nhds (show (1:ℝ)/2 < 2/3 by norm_num))
  filter_upwards [eventually_gt_atTop (1:ℕ), he] with n hn h
  obtain ⟨A,hA,hmin⟩ := signedMin_spec n
  refine ⟨A,hA,?_⟩
  rw [hmin]
  have hs : log (signedMin n) / log n < 2/3 := h
  have hu := (div_lt_iff₀ (log_pos_nat hn)).mp hs
  by_contra! hbad
  have hl := log_mono_nat (show 0 < n^2 by positivity) hbad
  rw [log_pow_nat, log_pow_nat] at hl
  norm_num at hl
  linarith

end TriangleFreeRank
end
