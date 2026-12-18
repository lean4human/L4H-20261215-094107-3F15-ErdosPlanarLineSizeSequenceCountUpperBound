import Wedge

namespace Profiles

open scoped Classical in
noncomputable def conflicts {V : Type} (x y : V → ℝ) (E : Finset (V × V)) :=
  (E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ Cross x y p.1 p.2

theorem mem_conflicts {V : Type} {x y : V → ℝ} {E : Finset (V × V)}
    {p : (V × V) × (V × V)} :
    p ∈ conflicts x y E ↔ (p.1 ∈ E ∧ p.2 ∈ E) ∧ p.1 ≠ p.2 ∧ Cross x y p.1 p.2 := by
  simp only [conflicts,Finset.mem_filter,Finset.mem_product]

theorem planar {V : Type} [DecidableEq V] (x y : V → ℝ) (inj : Function.Injective x)
    (E : Finset (V × V)) (ends : ∀ e ∈ E, x e.1 < x e.2) (P : Finset V) :
    (E.filter fun e => e.1 ∈ P ∧ e.2 ∈ P).card ≤ 3 * P.card +
      ((conflicts x y E).filter fun p =>
        p.1.1 ∈ P ∧ p.1.2 ∈ P ∧ p.2.1 ∈ P ∧ p.2.2 ∈ P).card := by
  let edges := E.filter fun e => e.1 ∈ P ∧ e.2 ∈ P
  let pairs := (conflicts x y E).filter fun p =>
    p.1.1 ∈ P ∧ p.1.2 ∈ P ∧ p.2.1 ∈ P ∧ p.2.2 ∈ P
  let kept := edges \ pairs.image Prod.fst
  have mem {e} (he : e ∈ kept) : e ∈ E ∧ e.1 ∈ P ∧ e.2 ∈ P :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
  have free : ∀ e ∈ kept, ∀ f ∈ kept, e ≠ f → ¬ Cross x y e f := by
    intro e he f hf ne cross
    obtain ⟨eE,a,b⟩ := mem he
    obtain ⟨fE,c,d⟩ := mem hf
    have hit : (e,f) ∈ pairs := Finset.mem_filter.mpr
      ⟨mem_conflicts.mpr ⟨⟨eE,fE⟩,ne,cross⟩,a,b,c,d⟩
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_image.mpr ⟨(e,f),hit,rfl⟩)
  have small := wedge x y inj P kept
    (fun e he => ⟨(mem he).2.1,(mem he).2.2,ends _ (mem he).1⟩) free
  exact (show edges.card ≤ kept.card + (pairs.image Prod.fst).card from
    Finset.card_le_card_sdiff_add_card).trans (Nat.add_le_add small Finset.card_image_le)

end Profiles
