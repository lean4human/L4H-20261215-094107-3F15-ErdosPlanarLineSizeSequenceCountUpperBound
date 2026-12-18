import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Profiles

open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Restore the colors on the prescribed vertices to recover an arbitrary coloring. -/
private theorem fixed_count (S : Finset V) (a : Fin q) :
    (univ.filter (fun c : V → Fin q => ∀ v ∈ S, c v = a)).card * q^S.card =
      q^(Fintype.card V) := by
  let C := univ.filter (fun c : V → Fin q => ∀ v ∈ S, c v = a)
  let e : (↥C × (↥S → Fin q)) ≃ (V → Fin q) :=
    { toFun := fun p v => if h : v ∈ S then p.2 ⟨v,h⟩ else p.1.val v
      invFun := fun c =>
        (⟨fun v => if v ∈ S then a else c v,
          mem_filter.mpr ⟨mem_univ _,fun v hv => by simp [hv]⟩⟩,fun v => c v.val)
      left_inv := by
        rintro ⟨c,f⟩
        refine Prod.ext (Subtype.ext ?_) ?_
        · funext v
          by_cases h : v ∈ S
          · simp [h,(mem_filter.mp c.property).2 v h]
          · simp [h]
        · funext v
          simp [v.property]
      right_inv := by
        intro c
        funext v
        by_cases h : v ∈ S <;> simp [h] }
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    using Fintype.card_congr e

/-- Each object with k distinct vertices survives on a fraction 1/q^k of
the colorings. Multiply by q^4 to use natural-number arithmetic throughout. -/
private theorem total {ι : Type} (A : Finset ι) (verts : ι → Finset V)
    (a : Fin q) (d : ℕ) (size : ∀ x ∈ A, (verts x).card + d = 4) :
    (∑ c : V → Fin q, (A.filter (fun x => ∀ v ∈ verts x, c v = a)).card) * q^4 =
      A.card * q^d * q^(Fintype.card V) := by
  have count (c : V → Fin q) :
      (A.filter (fun x => ∀ v ∈ verts x, c v = a)).card =
        ∑ x ∈ A, (if ∀ v ∈ verts x, c v = a then 1 else 0 : ℕ) := by simp
  simp_rw [count]
  rw [sum_comm, sum_mul]
  calc
    _ = ∑ _ ∈ A, q^d * q^(Fintype.card V) := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_boole, Nat.cast_id, ← size x hx, pow_add, ← mul_assoc, fixed_count]
      exact Nat.mul_comm _ _
    _ = _ := by simp [mul_assoc]

theorem sample {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (C : Finset ((V × V) × (V × V))) (ends : ∀ e ∈ E, e.1 ≠ e.2)
    (four : ∀ p ∈ C, ({p.1.1,p.1.2,p.2.1,p.2.2} : Finset V).card = 4)
    (planar : ∀ P : Finset V,
      (E.filter fun e => e.1 ∈ P ∧ e.2 ∈ P).card ≤ 3 * P.card +
      (C.filter fun p => p.1.1 ∈ P ∧ p.1.2 ∈ P ∧ p.2.1 ∈ P ∧ p.2.2 ∈ P).card)
    (q : ℕ) (hq : 0 < q) : E.card*q^2 ≤ 3*Fintype.card V*q^3 + C.card := by
  let a : Fin q := ⟨0,hq⟩
  let P (c : V → Fin q) := univ.filter fun v => c v = a
  have p := total (univ : Finset V) (fun v => {v}) a 3 (by simp)
  have e := total E (fun e => {e.1,e.2}) a 2 (by intro i hi; simp [ends i hi])
  have f := total C (fun p => {p.1.1,p.1.2,p.2.1,p.2.2}) a 0 (by simpa using four)
  have le := Nat.mul_le_mul_right (q^4)
    (sum_le_sum (s := univ) fun c _ => planar (P c))
  rw [sum_add_distrib, ← mul_sum, add_mul, mul_assoc] at le
  simp only [P, mem_filter, mem_univ, true_and] at le
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, card_univ,
    pow_zero, mul_one] at p e f
  rw [p,e,f] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q^(Fintype.card V) from Nat.pow_pos hq)
  simpa only [Nat.add_mul, Nat.mul_assoc] using le

end Profiles
