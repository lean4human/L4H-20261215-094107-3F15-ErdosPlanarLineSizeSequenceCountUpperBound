import Target

namespace Profiles

open Erdos733Target

private noncomputable def shear (t : ℝ) (p : Point) := p 0 + t * p 1

private theorem point_ext {p q : Point} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem separate (P : Finset Point) :
    ∃ t : ℝ, Function.Injective (fun p : ↥P => shear t p.val) := by
  let bad (u : ↥P × ↥P) := (u.2.val 0 - u.1.val 0) / (u.1.val 1 - u.2.val 1)
  obtain ⟨t, ht⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨t, ?_⟩
  intro p q eq
  change p.val 0 + t * p.val 1 = q.val 0 + t * q.val 1 at eq
  by_cases h : p.val 1 = q.val 1
  · rw [h] at eq
    exact Subtype.ext (point_ext (add_right_cancel eq) h)
  · exfalso
    apply ht
    refine ⟨(p,q), ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)

private theorem line_eq (l : Line) {p q : Point} (hp : p ∈ l.val) (hq : q ∈ l.val)
    (t : ℝ) (sep : shear t q ≠ shear t p) :
    ∃ a b : ℝ, ∀ v : Point, v ∈ l.val ↔ v 1 = a * shear t v + b := by
  let a := (q 1 - p 1) / (shear t q - shear t p)
  have slope : q 1 - p 1 = a * (shear t q - shear t p) :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr sep)).symm
  have dir (v : Point) : v - p ∈ l.val.direction ↔ v ∈ l.val :=
    AffineSubspace.vsub_right_mem_direction_iff_mem hp v
  let d : l.val.direction := ⟨q - p, (dir q).mpr hq⟩
  have nd : d ≠ 0 := by
    intro e
    have h : q - p = 0 := congrArg Subtype.val e
    exact sep (congrArg (shear t) (sub_eq_zero.mp h))
  refine ⟨a, p 1 - a * shear t p, ?_⟩
  intro v
  rw [← dir]
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) d nd).mp l.property.2
      (⟨v - p, hv⟩ : l.val.direction)
    have vec : c • (q - p) = v - p := congrArg Subtype.val hc
    have coord (i : Fin 2) : c * (q i - p i) = v i - p i := by
      simpa using congrArg (fun w : Point => w i) vec
    have lin : c * (shear t q - shear t p) = shear t v - shear t p := by
      unfold shear
      linear_combination coord 0 + t * coord 1
    have y := coord 1
    rw [slope, mul_left_comm, lin] at y
    linarith
  · intro hv
    let c := (shear t v - shear t p) / (shear t q - shear t p)
    have lin : c * (shear t q - shear t p) = shear t v - shear t p :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr sep)
    have y : c * (q 1 - p 1) = v 1 - p 1 := by
      rw [slope, mul_left_comm, lin]
      linarith
    have x : c * (q 0 - p 0) = v 0 - p 0 := by
      unfold shear at lin
      linear_combination lin - t * y
    have vec : c • (q - p) = v - p := point_ext (by simpa using x) (by simpa using y)
    rw [← vec]
    exact l.val.direction.smul_mem c d.property

theorem coordinates (P : Finset Erdos733Target.Point) (L : Finset Erdos733Target.Line)
    (h : ∀ l ∈ L, 2 ≤ Erdos733Target.lineSize P l) :
    ∃ (x y : ↥P → ℝ) (a b : ↥L → ℝ), Function.Injective x ∧
      (∀ l m, a l = a m → b l = b m → l = m) ∧
      ∀ (v : ↥P) (l : ↥L), v.val ∈ l.val.val ↔ y v = a l * x v + b l := by
  classical
  obtain ⟨t, ht⟩ := separate P
  have each (l : ↥L) : ∃ a b : ℝ, ∀ v : Point, v ∈ l.val.val ↔ v 1 = a * shear t v + b := by
    have size := h l.val l.property
    unfold lineSize at size
    obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp size
    obtain ⟨hpP, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqP, hql⟩ := Finset.mem_filter.mp hq
    apply line_eq l.val hpl hql t
    exact fun e => ne (congrArg Subtype.val (ht (a₁ := ⟨q,hqP⟩) (a₂ := ⟨p,hpP⟩) e)).symm
  choose a b graph using each
  refine ⟨fun p => shear t p.val, fun p => p.val 1, a, b, ht, ?_, fun v l => graph l v.val⟩
  intro l m ha hb
  apply Subtype.ext
  apply Subtype.ext
  apply AffineSubspace.ext
  intro v
  rw [graph l v, graph m v, ha, hb]

end Profiles
