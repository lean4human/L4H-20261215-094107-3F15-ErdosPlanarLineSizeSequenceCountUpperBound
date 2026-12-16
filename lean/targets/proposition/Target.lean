import Mathlib

abbrev Erdos733Target.Point := EuclideanSpace ℝ (Fin 2)

abbrev Erdos733Target.Line :=
  {line : AffineSubspace ℝ Erdos733Target.Point //
    (line : Set Erdos733Target.Point).Nonempty ∧ Module.finrank ℝ line.direction = 1}

open scoped Classical in
noncomputable def Erdos733Target.lineSize
    (points : Finset Erdos733Target.Point) (line : Erdos733Target.Line) : ℕ :=
  (points.filter fun point => point ∈ line.1).card

def Erdos733Target.profiles (n : ℕ) : Set (List ℕ) :=
  {sizes |
    ∃ points : Finset Erdos733Target.Point, points.card = n ∧
      ∃ lines : Finset Erdos733Target.Line,
        (∀ line : Erdos733Target.Line,
          line ∈ lines ↔ 2 ≤ Erdos733Target.lineSize points line) ∧
        sizes = (lines.val.map (Erdos733Target.lineSize points)).sort (· ≤ ·)}

def wishpool_target_prop : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n →
      (Erdos733Target.profiles n).Finite ∧
        ((Erdos733Target.profiles n).ncard : ℝ) < Real.exp (C * Real.sqrt (n : ℝ))
