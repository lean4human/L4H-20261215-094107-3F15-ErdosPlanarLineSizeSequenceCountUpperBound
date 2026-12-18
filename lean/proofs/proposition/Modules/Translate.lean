import Coordinates
import Drawing

namespace Profiles

theorem translate (P : Finset Erdos733Target.Point) (L : Finset Erdos733Target.Line)
    (k : ℕ) (hk : 2 ≤ k) (rich : ∀ l ∈ L, k ≤ Erdos733Target.lineSize P l) :
    ∃ (x y : ↥P → ℝ) (a b : ↥L → ℝ), Function.Injective x ∧ UniqueLines a b ∧
      ∀ i, k ≤ (pointsOn x y a b i).card := by
  classical
  obtain ⟨x, y, a, b, inj, uniq, graph⟩ := coordinates P L (fun l hl => hk.trans (rich l hl))
  refine ⟨x, y, a, b, inj, uniq, ?_⟩
  intro i
  have eq : (pointsOn x y a b i).image Subtype.val =
      P.filter (fun p => p ∈ i.val.val) := by
    ext p
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.property, (graph v i).mpr (Finset.mem_filter.mp hv).2⟩
    · rintro ⟨hp, hl⟩
      exact ⟨⟨p, hp⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (graph ⟨p, hp⟩ i).mp hl⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, eq]
  exact rich i.val i.property

end Profiles
