import TriangleFreeRank
import Lean.Util.CollectAxioms

/-!
The checks below restate both optimization problems using matrices and scalar
equations. The types of the conclusions can be read without opening the proof
library. An extra axiom in any audited theorem makes this file fail.
-/

open Filter TriangleFreeRank
open scoped Topology
noncomputable section
namespace Audit

def realMinimum (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i, A i i ≠ 0) ∧
    (∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k) ∧ A.rank = r}

def signedMinimum (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i, A i i = 1) ∧ (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
    (∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k) ∧ A.rank = r}

theorem realExponent :
    Tendsto (fun n : ℕ => Real.log (realMinimum n) / Real.log n)
      atTop (𝓝 (1/2 : ℝ)) := by
  have eq : realMinimum = realMin := by
    funext n
    apply congrArg sInf
    ext r
    constructor
    · rintro ⟨A, hd, ht, hr⟩
      exact ⟨A, ⟨hd, ht⟩, hr⟩
    · rintro ⟨A, h, hr⟩
      exact ⟨A, h.diag, h.triangle, hr⟩
  rw [eq]
  exact real_limit

theorem signedExponent :
    Tendsto (fun n : ℕ => Real.log (signedMinimum n) / Real.log n)
      atTop (𝓝 (1/2 : ℝ)) := by
  have eq : signedMinimum = signedMin := by
    funext n
    apply congrArg sInf
    ext r
    constructor
    · rintro ⟨A, hd, hs, ht, hr⟩
      exact ⟨A, ⟨⟨fun i => (hd i).trans_ne one_ne_zero, ht⟩, hs, hd⟩, hr⟩
    · rintro ⟨A, h, hr⟩
      exact ⟨A, h.unit_diag, h.signed, h.triangle, hr⟩
  rw [eq]
  exact signed_limit

theorem counterexamples :
    ∀ᶠ n : ℕ in atTop, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i, A i i = 1) ∧ (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) ∧
      (∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k) ∧ A.rank ^ 3 < n ^ 2 := by
  filter_upwards [eventual_counterexamples] with n hn
  obtain ⟨A, h, hr⟩ := hn
  exact ⟨A, h.unit_diag, h.signed, h.triangle, hr⟩

#print realMinimum
#print signedMinimum
#check realExponent
#check signedExponent
#check counterexamples
#print HalfExponent

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``rank_lower, ``Seed.lift, ``Seed.amplify,
                ``signed_limit, ``real_limit, ``signed_asymptotic, ``real_asymptotic,
                ``eventual_counterexamples, ``realExponent, ``signedExponent, ``counterexamples] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms: {unexpected}"
    Lean.logInfo m!"{decl}: {axioms}"

end Audit
end
