import TriangleFreeRank.Size
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# The supremum of log(order) / log(rank)

Every admissible seed has efficiency at most two by the diagonal argument.
Amplification sends an upper bound b on all efficiencies to a new upper bound
2b - 2. Applying this to their supremum proves sharpness.
-/

open Filter
open scoped Topology
open Matrix Finset
open scoped Classical
noncomputable section
namespace TriangleFreeRank

open Real

variable {v r n : ℕ}

lemma log_pos_nat {m : ℕ} (hm : 1 < m) : 0 < log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast hm)

lemma log_mono_nat {a b : ℕ} (ha : 0 < a) (h : a ≤ b) :
    log (a : ℝ) ≤ log (b : ℝ) :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

lemma log_pow_nat (a k : ℕ) : log ((a^k : ℕ) : ℝ) = (k : ℝ) * log (a : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]

lemma log_mul_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    log ((a*b : ℕ) : ℝ) = log (a : ℝ) + log (b : ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

/-- Use reciprocal exponents so that the improvement estimate is affine. -/
def efficiencies : Set ℝ :=
  {x | ∃ v r : ℕ, Nonempty (Seed v r) ∧ x = log v / log r}

private lemma one_mem : (1 : ℝ) ∈ efficiencies := by
  refine ⟨2,2,⟨⟨1, identity_admissible 2, 1, 1, by simp, by decide, by decide⟩⟩, ?_⟩
  exact (div_self (log_pos_nat (by decide : 1 < (2:ℕ))).ne').symm

private lemma eff_upper : (2 : ℝ) ∈ upperBounds efficiencies := by
  rintro _ ⟨v,r,⟨S⟩,rfl⟩
  have hr : S.H.rank ≤ r := by
    rw [S.fact]
    exact (rank_mul_le_left _ _).trans S.X.rank_le_width
  have h := (rank_lower S.good.toAdmissible).trans (Nat.pow_le_pow_left hr 2)
  apply (div_le_iff₀ (log_pos_nat S.hr)).2
  simpa only [log_pow_nat, Nat.cast_ofNat] using log_mono_nat (Nat.zero_lt_of_lt S.hv) h

/-- Eliminate a lower-order error without exchanging two limits. -/
private lemma remove_error {x y C : ℝ} (m : ℕ)
    (h : ∀ d : ℕ, m ≤ d → (d : ℝ)^3 * x ≤ (d : ℝ)^3 * y + (d : ℝ)^2 * C) :
    x ≤ y := by
  by_contra! hxy
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (x-y))
  let d := n + m + 1
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn' := hn.trans_le (show (n : ℝ) ≤ d by exact_mod_cast (show n ≤ d by omega))
  have hs := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr hxy)).mp hn') (sq_pos_of_pos hd)
  linarith only [hs,h d (by omega)]

private lemma improve {b : ℝ} (hb : b ∈ upperBounds efficiencies) :
    2*b-2 ∈ upperBounds efficiencies := by
  have hb₀ : 0 ≤ b := zero_le_one.trans (hb one_mem)
  rintro _ ⟨v,r,⟨S⟩,rfl⟩
  apply (div_le_iff₀ (log_pos_nat S.hr)).2
  refine remove_error (C := 12*b*log r) (v*2) ?_
  intro d hd
  have hv := S.hv
  have hr := S.hr
  have hd₀ : 0 < d := by omega
  have hvk : 1 < v^(d^3) := Nat.one_lt_pow (by positivity) hv
  have hrk : 0 < r^(d^3) := by positivity
  have big : 1 < v^(d^3) * (r^(d^3) * r^(d^3)) :=
    hvk.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨A,hA,hR⟩ := S.amplify hd
  obtain ⟨U⟩ := seed_exists hA big
  have eff := hb (show log (v^(d^3) * (r^(d^3) * r^(d^3)) : ℕ) / log A.rank ∈
    efficiencies from ⟨_,_,⟨U⟩,rfl⟩)
  have ineq := ((div_le_iff₀ (log_pos_nat U.hr)).mp eff).trans
    (mul_le_mul_of_nonneg_left (log_mono_nat (Nat.zero_lt_of_lt U.hr) hR) hb₀)
  rw [log_mul_nat (by positivity) (by positivity), log_mul_nat hrk hrk] at ineq
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ineq
  linarith only [ineq]

theorem sup_efficiencies : sSup efficiencies = 2 := by
  have h : efficiencies.Nonempty := ⟨_,one_mem⟩
  have h' : sSup efficiencies ∈ upperBounds efficiencies :=
    fun _ hx => le_csSup ⟨_, eff_upper⟩ hx
  exact le_antisymm (csSup_le h eff_upper) (by linarith [csSup_le h (improve h')])

theorem efficient_seed {a : ℝ} (ha : 1/2 < a) :
    ∃ v r : ℕ, Nonempty (Seed v r) ∧ log r < a * log v := by
  have ha₀ : 0 < a := by linarith
  have hs : 1/a < sSup efficiencies := by
    rw [sup_efficiencies, div_lt_iff₀ ha₀]
    linarith
  obtain ⟨_,⟨v,r,⟨S⟩,rfl⟩,hh⟩ := exists_lt_of_lt_csSup ⟨_,one_mem⟩ hs
  refine ⟨v,r,⟨S⟩,?_⟩
  linarith only [(div_lt_div_iff₀ ha₀ (log_pos_nat S.hr)).mp hh]

end TriangleFreeRank
end
