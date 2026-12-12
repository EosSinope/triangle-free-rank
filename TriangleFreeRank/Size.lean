import TriangleFreeRank.Lift

/-!
# Bounding the overhead

Choose k = d³ and B = r^(d²). The order grows like (v r²)^(d³).
The rank bound is r^(2d³ + 12d²), with a lower-order cost in the exponent.
-/

open Matrix Finset
open scoped Classical
noncomputable section
namespace TriangleFreeRank

namespace Seed

variable {v r d : ℕ}

private lemma small_power (hr : 1 < r) (d : ℕ) : d+1 ≤ r^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    exact (show d+1+1 ≤ (d+1)*2 by omega).trans (Nat.mul_le_mul ih hr)

private lemma color_bound (hr : 1 < r) (hd : v*2 ≤ d) :
    d^3*(v*2)+1 ≤ r^(4*d) := by
  have h : d^3*(v*2) ≤ d^4 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_left _ hd
  refine (Nat.succ_le_of_lt (h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self d)
    (show (4:ℕ) ≠ 0 by decide)))).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (small_power hr d) 4

private lemma radius_bound (hr : 1 < r) (d : ℕ) :
    d*(r^(d^2))^2+1 ≤ r^(d + d^2*2) := by
  rw [pow_add, pow_mul]
  have h : 1 ≤ (r^(d^2))^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (d+1)*(r^(d^2))^2 := by rw [add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (small_power hr d)

private lemma overhead (hr : 1 < r) (hd : v*2 ≤ d) (hp : 1 ≤ d) :
    (r^(d^2))^d * (r^(d^2))^d + d^3*(v*2) * (r^(d^3) *
      ((d*(r^(d^2))^2+1) * ((d^3*(v*2)+1)*r^(d^2))^d)) ≤ r^(2*d^3+12*d^2) := by
  have hc := color_bound hr hd
  have h₁ : (r^(d^2))^d * (r^(d^2))^d ≤ r^(2*d^3+11*d^2) := by
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  have h₂ : d^3*(v*2) * (r^(d^3) * ((d*(r^(d^2))^2+1) *
      ((d^3*(v*2)+1)*r^(d^2))^d)) ≤ r^(2*d^3+11*d^2) := by
    refine (Nat.mul_le_mul (Nat.le_of_succ_le hc) (Nat.mul_le_mul_left (r^(d^3))
      (Nat.mul_le_mul (radius_bound hr d) (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right (r^(d^2)) hc) d)))).trans ?_
    simp only [← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith [Nat.mul_le_mul_left d hp]
  calc
    _ ≤ r^(2*d^3+11*d^2) + r^(2*d^3+11*d^2) := Nat.add_le_add h₁ h₂
    _ ≤ r^(2*d^3+11*d^2+1) := by
      rw [pow_succ, ← Nat.mul_two]
      exact Nat.mul_le_mul_left _ hr
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- One amplification at scale d. No asymptotic notation is needed here. -/
theorem amplify (S : Seed v r) (hd : v*2 ≤ d) :
    ∃ A : Square (v^(d^3) * (r^(d^3) * r^(d^3))),
      SignedAdmissible A ∧ A.rank ≤ r^(2*d^3+12*d^2) := by
  have hv := S.hv
  have hp : 1 ≤ d := by omega
  have h := S.lift d (r^(d^2)) (d^3)
  have he : (r^(d^2))^d = r^(d^3) := by rw [← pow_mul]; ring
  have bound := overhead S.hr hd hp
  rw [he] at h bound
  obtain ⟨A,hA,hR⟩ := h
  exact ⟨A,hA,hR.trans bound⟩

end Seed

end TriangleFreeRank
end
