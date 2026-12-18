import Translate
import Crossings
import ProfileAnalytic
import ProfileEncoding

open Erdos733
namespace Profiles

private theorem integral_cap {m n i : ℕ}
    (bound : m * dyadicScale i ^ 3 ≤ 2304 * (n ^ 2 + n * dyadicScale i ^ 2)) :
    m ≤ dyadicAnalyticCap 4608 n i := by
  let k := dyadicScale i
  have pos : 0 < k := dyadicScale_pos i
  change m * k ^ 3 ≤ 2304 * (n ^ 2 + n * k ^ 2) at bound
  by_cases h : k^2 ≤ n
  · rw [dyadicAnalyticCap_of_sq_le h]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    change m*k^3 ≤ 4608 * n^2
    have z := Nat.mul_le_mul_left n h
    nlinarith
  · have lt := lt_of_not_ge h
    rw [dyadicAnalyticCap_of_lt_sq lt]
    apply (Nat.le_div_iff_mul_le pos).mpr
    apply le_of_mul_le_mul_right _ (pow_pos pos 2)
    have z := Nat.mul_le_mul_left n lt.le
    nlinarith

theorem caps {n : ℕ} (hn : 0 < n) (X : List ℕ) (hx : LineCompatible n X) (i : Fin n) :
    (dyadicBucket i (X : Multiset ℕ)).card ≤ dyadicAnalyticCap 4608 n i := by
  classical
  obtain ⟨P,hP,L,_,rfl⟩ := hx
  let S := L.filter fun l => InDyadicBucket i (lineCount P l)
  have hk : 2 ≤ dyadicScale i := by
    rw [dyadicScale, pow_succ]
    have : 0 < 2 ^ (i : ℕ) := by positivity
    omega
  have rich : ∀ l ∈ S, dyadicScale i ≤ Erdos733Target.lineSize P l :=
    fun _ hl => (Finset.mem_filter.mp hl).2.1
  obtain ⟨x,y,a,b,inj,uniq,large⟩ := translate P S _ hk rich
  have pv : 0 < Fintype.card (↥P) := by simpa [hP] using hn
  have hb := many_lines inj uniq _ hk pv large
  rw [Fintype.card_coe, Fintype.card_coe, hP] at hb
  rw [lineSizeSequence_toMultiset, dyadicBucket, lineSizeMultiset,
    Multiset.filter_map, Multiset.card_map]
  exact integral_cap hb

theorem profile_bound : ∃ (C : ℝ), 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (Erdos733Target.profiles n).Finite ∧
    ((Erdos733Target.profiles n).ncard : ℝ) < Real.exp (C * Real.sqrt n) := by
  obtain ⟨D,hD,est⟩ := cast_prod_dyadicAnalyticCap_le_exp_sqrt 4608 (by decide)
  refine ⟨D+1,by linarith,?_⟩
  intro n hn
  let cap := fun i : Fin n => dyadicAnalyticCap 4608 n i
  have sub : Erdos733Target.profiles n ⊆ compatibleSequences n := by
    rintro X ⟨P,hP,L,hL,rfl⟩
    exact ⟨P,hP,L,fun l hl => (hL l).mp hl,rfl⟩
  let : Finite (compatibleSequences n) :=
    finite_compatibleSequences_of_bucket_bounds n cap (caps hn)
  have fin : (compatibleSequences n).Finite := Set.toFinite _
  refine ⟨fin.subset sub,?_⟩
  have count := natCard_compatibleSequences_le_of_bucket_bounds n cap (caps hn)
  have nn := Set.ncard_le_ncard sub fin
  rw [← Nat.card_coe_set_eq] at nn
  have step := nn.trans count
  apply lt_of_le_of_lt _ (show Real.exp (D * Real.sqrt n) < Real.exp ((D+1) * Real.sqrt n) from
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith) (by positivity)))
  exact le_trans (Nat.cast_le.mpr step) (est n n)

end Profiles
