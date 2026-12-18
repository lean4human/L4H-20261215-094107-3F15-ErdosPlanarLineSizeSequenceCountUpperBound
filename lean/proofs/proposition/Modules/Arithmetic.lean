import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Nat

namespace Profiles

/-- Optimize the discrete sampling bound with a positive integer sample parameter. -/
theorem rich_arithmetic (m n k E : ℕ) (hk : 2 ≤ k) (hn : 0 < n)
    (lower : (k-1)*m ≤ E)
    (upper : ∀ q : ℕ, 0 < q → E*q^2 ≤ 3*n*q^3 + m^2) :
    m * k^3 ≤ 2304 * (n^2 + n*k^2) := by
  have mk : m*k ≤ 2*E := by
    have h := Nat.mul_le_mul_left m (show k ≤ 2*(k-1) by omega)
    rw [Nat.mul_left_comm, Nat.mul_comm m (k-1)] at h
    omega
  by_cases small : E < 6*n
  · calc
      m*k^3 = m*k*k^2 := by ring
      _ ≤ 12*n*k^2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2304*(n^2+n*k^2) := by rw [Nat.mul_assoc]; omega
  by_cases empty : m = 0
  · simp [empty]
  let q := E / (6*n)
  have den : 0 < 6*n := by omega
  have pos : 0 < q := (Nat.div_pos (by omega) den)
  have le : 6*n*q ≤ E := Nat.mul_div_le E (6*n)
  have big : E ≤ 12*n*q := by
    have bottom := Nat.mul_le_mul_left (6*n) (show 1 ≤ q from pos)
    have half : E < 6*n * (q+1) :=
      (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm _ _)
    rw [Nat.mul_add, Nat.mul_one] at half
    rw [Nat.mul_one] at bottom
    rw [show 12*n*q = 2*(6*n*q) by ring]
    omega
  have sample_bound : E*q^2 ≤ 2*m^2 := by
    have h := Nat.mul_le_mul_right (q^2) le
    rw [show 6*n*q*q^2 = 2*(3*n*q^3) by ring] at h
    have u := upper q pos
    omega
  have cap : m^2 * (m*k^3) ≤ m^2 * (2304*n^2) := by
    calc
      m^2 * (m*k^3) = (m*k)^3 := by ring
      _ ≤ (2*E)^3 := Nat.pow_le_pow_left mk _
      _ = (8*E) * E^2 := by ring
      _ ≤ (8*E) * (12*n*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)
      _ = (1152*n^2)*(E*q^2) := by ring
      _ ≤ (1152*n^2)*(2*m^2) := Nat.mul_le_mul_left _ sample_bound
      _ = m^2 * (2304*n^2) := by ring
  have mp : 0 < m^2 := Nat.pow_pos (by omega)
  exact (Nat.le_of_mul_le_mul_left cap mp).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end Profiles
