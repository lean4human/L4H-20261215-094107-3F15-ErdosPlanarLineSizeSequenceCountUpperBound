import Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped Classical

namespace Profiles

variable {V L : Type}

noncomputable def segments (x : V → ℝ) (S : Finset V) :=
  (S ×ˢ S).filter fun e => x e.1 < x e.2 ∧ ∀ w ∈ S, x e.1 < x w → x w < x e.2 → False

theorem has_seg {x : V → ℝ} {S : Finset V} {e : V × V} (h : e ∈ segments x S) :
    (e.1 ∈ S ∧ e.2 ∈ S) ∧ x e.1 < x e.2 ∧
    ∀ w ∈ S, x e.1 < x w → x w < x e.2 → False :=
  ⟨mem_product.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem segments_lower (x : V → ℝ) (inj : Function.Injective x) (S : Finset V) :
    S.card - 1 ≤ (segments x S).card := by
  by_cases h : S.Nonempty
  · obtain ⟨v,hv,last⟩ := S.exists_max_image x h
    have sub : S.erase v ⊆ (segments x S).image Prod.fst := by
      intro u hu
      obtain ⟨ne,mem⟩ := mem_erase.mp hu
      have lt := lt_of_le_of_ne (last u mem) (fun e => ne (inj e))
      have has : (S.filter fun w => x u < x w).Nonempty :=
        ⟨v,mem_filter.mpr ⟨hv,lt⟩⟩
      obtain ⟨w,hw,next⟩ := exists_min_image _ x has
      obtain ⟨inS,uw⟩ := mem_filter.mp hw
      refine mem_image.mpr ⟨(u,w),mem_filter.mpr
        ⟨mem_product.mpr ⟨mem,inS⟩,uw,?_⟩,rfl⟩
      exact fun t ht ut tw => (next t (mem_filter.mpr ⟨ht,ut⟩)).not_gt tw
    rw [← card_erase_of_mem hv]
    exact (card_le_card sub).trans card_image_le
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem seg_unique {x : V → ℝ} (inj : Function.Injective x) {S : Finset V} {e f : V × V}
    (he : e ∈ segments x S) (hf : f ∈ segments x S) {t : ℝ}
    (l : x e.1 < t) (r : t < x e.2) (l' : x f.1 < t) (r' : t < x f.2) : e = f := by
  obtain ⟨⟨ea,eb⟩,_,es⟩ := has_seg he
  obtain ⟨⟨fa,fb⟩,_,fs⟩ := has_seg hf
  apply Prod.ext
  · apply inj
    exact le_antisymm (le_of_not_gt fun h => fs _ ea h (l.trans r'))
      (le_of_not_gt fun h => es _ fa h (l'.trans r))
  · apply inj
    exact le_antisymm (le_of_not_gt fun h => es _ fb (l.trans r') h)
      (le_of_not_gt fun h => fs _ eb (l'.trans r) h)

variable (x y : V → ℝ) (a b : L → ℝ)

noncomputable def pointsOn [Fintype V] (i : L) :=
  univ.filter fun p : V => y p = a i * x p + b i

noncomputable def drawing [Fintype V] [Fintype L] :=
  univ.biUnion fun i : L => segments x (pointsOn x y a b i)

def UniqueLines := ∀ i j, a i = a j → b i = b j → i = j

variable {x y a b}

theorem two_eq (uniq : UniqueLines a b) {i j : L} {s t : ℝ}
    (hs : a i * s + b i = a j * s + b j) (ht : a i * t + b i = a j * t + b j)
    (ne : s ≠ t) : i = j := by
  have z : (a i - a j) * (s-t) = 0 := by linarith
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne))
  rw [e] at hs
  exact uniq i j e (add_left_cancel hs)

variable [Fintype V] {i j : L} {e f : V × V}

theorem on_carrier (h : e ∈ segments x (pointsOn x y a b i)) (t : ℝ) :
    atX x y e t = a i * t + b i := by
  obtain ⟨⟨p,q⟩,lt,_⟩ := has_seg h
  have hp := (mem_filter.mp p).2
  have hq := (mem_filter.mp q).2
  have m : slope x y e = a i := by
    apply (div_eq_iff (sub_ne_zero.mpr lt.ne')).2
    rw [hp,hq]
    ring
  rw [atX,m,hp]
  ring

theorem single_carrier (uniq : UniqueLines a b)
    (hi : e ∈ segments x (pointsOn x y a b i))
    (hj : e ∈ segments x (pointsOn x y a b j)) : i = j := by
  obtain ⟨⟨p,q⟩,lt,_⟩ := has_seg hi
  obtain ⟨⟨u,v⟩,_,_⟩ := has_seg hj
  exact two_eq uniq ((mem_filter.mp p).2.symm.trans (mem_filter.mp u).2)
    ((mem_filter.mp q).2.symm.trans (mem_filter.mp v).2) lt.ne

variable [Fintype L]

theorem draw_count (inj : Function.Injective x) (uniq : UniqueLines a b) (k : ℕ)
    (rich : ∀ i, k ≤ (pointsOn x y a b i).card) :
    (k-1) * Fintype.card L ≤ (drawing x y a b).card := by
  unfold drawing
  rw [card_biUnion]
  · rw [mul_comm, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => (Nat.sub_le_sub_right (rich i) 1).trans (segments_lower x inj _)
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne (single_carrier uniq hi hj)

end Profiles
