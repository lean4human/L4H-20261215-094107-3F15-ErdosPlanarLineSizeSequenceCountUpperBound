import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

namespace Profiles
variable {V : Type}

noncomputable def slope (x y : V → ℝ) (e : V × V) := (y e.2 - y e.1) / (x e.2 - x e.1)
noncomputable def atX (x y : V → ℝ) (e : V × V) (t : ℝ) :=
  y e.1 + (t - x e.1) * slope x y e

def Cross (x y : V → ℝ) (e f : V × V) :=
  ∃ t : ℝ, x e.1 < t ∧ t < x e.2 ∧ x f.1 < t ∧ t < x f.2 ∧
    atX x y e t = atX x y f t

end Profiles
