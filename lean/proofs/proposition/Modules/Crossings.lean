import Drawing
import Planar
import Sampling
import Arithmetic

open Finset
open scoped Classical

namespace Profiles
variable {V L : Type} [Fintype V] [Fintype L]
    {x y : V → ℝ} {a b : L → ℝ} {e f g h : V × V} {i j : L}

omit [Fintype L] in
private theorem intersection (inj : Function.Injective x)
    (he : e ∈ segments x (pointsOn x y a b i))
    (hf : f ∈ segments x (pointsOn x y a b j)) (diff : e ≠ f) (hit : Cross x y e f) :
    i ≠ j ∧ ∃ t, (x e.1 < t ∧ t < x e.2) ∧ (x f.1 < t ∧ t < x f.2) ∧
      a i * t + b i = a j * t + b j := by
  obtain ⟨t,l,r,u,v,eq⟩ := hit
  rw [on_carrier he, on_carrier hf] at eq
  refine ⟨?_, t, ⟨l,r⟩, ⟨u,v⟩,eq⟩
  rintro rfl
  exact diff (seg_unique inj he hf l r u v)

omit [Fintype L] in
private theorem four_points (inj : Function.Injective x) (uniq : UniqueLines a b)
    (he : e ∈ segments x (pointsOn x y a b i))
    (hf : f ∈ segments x (pointsOn x y a b j)) (diff : e ≠ f) (hit : Cross x y e f) :
    ({e.1,e.2,f.1,f.2} : Finset V).card = 4 := by
  obtain ⟨ne,t,⟨l,r⟩,⟨u,v⟩,eq⟩ := intersection inj he hf diff hit
  have sep {s w : V} (hs : s ∈ pointsOn x y a b i) (hw : w ∈ pointsOn x y a b j)
      (nt : x s ≠ t) : s ≠ w := by
    rintro rfl
    exact ne (two_eq uniq ((mem_filter.mp hs).2.symm.trans (mem_filter.mp hw).2) eq nt)
  obtain ⟨⟨p,q⟩,lt,_⟩ := has_seg he
  obtain ⟨⟨c,d⟩,lt',_⟩ := has_seg hf
  have ee : e.1 ≠ e.2 := fun hh => lt.ne (congrArg x hh)
  have ff : f.1 ≠ f.2 := fun hh => lt'.ne (congrArg x hh)
  simp [ee,ff,sep p c l.ne,sep p d l.ne,sep q c r.ne',sep q d r.ne']

omit [Fintype L] in
private theorem unique_cross (inj : Function.Injective x) (uniq : UniqueLines a b)
    (he : e ∈ segments x (pointsOn x y a b i))
    (hf : f ∈ segments x (pointsOn x y a b j))
    (hg : g ∈ segments x (pointsOn x y a b i))
    (hh : h ∈ segments x (pointsOn x y a b j))
    (d1 : e ≠ f) (h1 : Cross x y e f) (d2 : g ≠ h) (h2 : Cross x y g h) :
    e = g ∧ f = h := by
  obtain ⟨ne,t,⟨l,r⟩,⟨u,v⟩,eq⟩ := intersection inj he hf d1 h1
  obtain ⟨_,s,⟨l',r'⟩,⟨u',v'⟩,eq'⟩ := intersection inj hg hh d2 h2
  have same : t = s := Classical.byContradiction fun hne => ne (two_eq uniq eq eq' hne)
  subst s
  exact ⟨seg_unique inj he hg l r l' r', seg_unique inj hf hh u v u' v'⟩

theorem many_lines (inj : Function.Injective x) (uniq : UniqueLines a b)
    (k : ℕ) (hk : 2 ≤ k) (hn : 0 < Fintype.card V)
    (rich : ∀ i, k ≤ (pointsOn x y a b i).card) :
    Fintype.card L * k^3 ≤ 2304 * ((Fintype.card V)^2 + Fintype.card V*k^2) := by
  classical
  cases isEmpty_or_nonempty L with
  | inl h => simp
  | inr h =>
    let E := drawing x y a b
    have labels (e) (he : e ∈ E) : ∃ i, e ∈ segments x (pointsOn x y a b i) := by
      obtain ⟨i,_,mem⟩ := mem_biUnion.mp he
      exact ⟨i,mem⟩
    choose! label good using labels
    have ends : ∀ e ∈ E, x e.1 < x e.2 := fun e he => (has_seg (good e he)).2.1
    let C := conflicts x y E
    let pair := fun p : (V × V) × (V × V) => (label p.1,label p.2)
    have bound : C.card ≤ Fintype.card L ^ 2 := by
      rw [sq, ← Fintype.card_prod, ← card_univ]
      apply card_le_card_of_injOn pair (fun _ _ => mem_univ _)
      intro p hp r hr eq
      obtain ⟨⟨p1,p2⟩,d1,h1⟩ := mem_conflicts.mp hp
      obtain ⟨⟨r1,r2⟩,d2,h2⟩ := mem_conflicts.mp hr
      have g1 := good _ r1
      have g2 := good _ r2
      rw [← show label p.1 = label r.1 from congrArg Prod.fst eq] at g1
      rw [← show label p.2 = label r.2 from congrArg Prod.snd eq] at g2
      obtain ⟨t,u⟩ := unique_cross inj uniq (good _ p1) (good _ p2) g1 g2 d1 h1 d2 h2
      exact Prod.ext t u
    have four : ∀ p ∈ C, ({p.1.1,p.1.2,p.2.1,p.2.2} : Finset V).card = 4 := by
      intro p hp
      obtain ⟨⟨p1,p2⟩,d1,h1⟩ := mem_conflicts.mp hp
      exact four_points inj uniq (good _ p1) (good _ p2) d1 h1
    apply rich_arithmetic _ _ _ E.card hk hn (draw_count inj uniq k rich)
    intro q hq
    have ze : ∀ e ∈ E, e.1 ≠ e.2 := fun e he eq => (ends e he).ne (congrArg x eq)
    exact (sample E C ze four (planar x y inj E ends) q hq).trans (Nat.add_le_add_left bound _)

end Profiles
