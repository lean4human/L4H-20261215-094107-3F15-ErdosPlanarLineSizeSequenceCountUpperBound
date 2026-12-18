import Geometry
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Profiles

namespace Wedge

variable {V : Type} {x y : V → ℝ} {P : Finset V} {E : Finset (V × V)}
  {e f g h : V × V} {w : V}

private lemma start (x y : V → ℝ) (e : V × V) :
    atX x y e (x e.1) = y e.1 := by simp [atX]

private lemma finish (x y : V → ℝ) (e : V × V) (he : x e.1 < x e.2) :
    atX x y e (x e.2) = y e.2 := by
  rw [atX,slope,mul_div_cancel₀ _ (sub_ne_zero.mpr he.ne')]
  ring

private lemma ordered (same : e.1 = f.1) (sl : slope x y e ≤ slope x y f)
    {z : ℝ} (after : x e.1 < z) : atX x y e z ≤ atX x y f z := by
  unfold atX
  rw [← same]
  exact add_le_add_right (mul_le_mul_of_nonneg_left sl (sub_nonneg.mpr after.le)) _

private lemma strict (same : e.1 = f.1) (sl : slope x y e < slope x y f)
    {z : ℝ} (after : x e.1 < z) : atX x y e z < atX x y f z := by
  unfold atX
  rw [← same]
  exact add_lt_add_right (mul_lt_mul_of_pos_left sl (sub_pos.mpr after)) _

private lemma interpolate (x y : V → ℝ) (e : V × V) (a b p q : ℝ) (ne : q + p ≠ 0) :
    (q + p) * atX x y e ((q*a+p*b)/(q+p)) =
      q * atX x y e a + p * atX x y e b := by
  unfold atX
  rw [mul_add,← mul_assoc,mul_sub,mul_div_cancel₀ _ ne]
  ring

/-- Changing strict vertical order would give a crossing by interpolation. -/
private theorem preserve {a b : ℝ} (nc : ¬ Cross x y e f)
    (a₁ : x e.1 ≤ a) (a₂ : x f.1 ≤ a) (b₁ : b ≤ x e.2) (b₂ : b ≤ x f.2)
    (ab : a < b) (before : atX x y e a < atX x y f a) :
    atX x y e b ≤ atX x y f b := by
  by_contra! flip
  let p := atX x y f a - atX x y e a
  let q := atX x y e b - atX x y f b
  have pos : 0 < p := sub_pos.mpr before
  have pos' : 0 < q := sub_pos.mpr flip
  have den := add_pos pos' pos
  let z := (q*a+p*b)/(q+p)
  have lo : a < z := (lt_div_iff₀ den).mpr (by nlinarith [mul_lt_mul_of_pos_left ab pos])
  have hi : z < b := (div_lt_iff₀ den).mpr (by nlinarith [mul_lt_mul_of_pos_left ab pos'])
  refine nc ⟨z,a₁.trans_lt lo,hi.trans_le b₁,a₂.trans_lt lo,hi.trans_le b₂,?_⟩
  apply mul_left_cancel₀ den.ne'
  rw [interpolate x y e a b p q den.ne',interpolate x y f a b p q den.ne']
  unfold p q
  ring

private theorem same_slope (free : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ¬ Cross x y e f)
    (ends : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ x e.1 < x e.2)
    (he : e ∈ E) (hf : f ∈ E) (same : e.1 = f.1)
    (sl : slope x y e = slope x y f) : e = f := by
  by_contra ne
  have le := (ends e he).2.2
  have lf := (ends f hf).2.2
  rw [← same] at lf
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min le lf)
  refine free e he f hf ne ⟨a,ha,ha'.trans_le (min_le_left _ _),
    by rwa [← same],ha'.trans_le (min_le_right _ _),?_⟩
  rw [atX,atX,same,sl]

private structure Inside (x y : V → ℝ) (e f : V × V) (w : V) : Prop where
  after : x e.1 < x w
  left : x w ≤ x e.2
  right : x w ≤ x f.2
  lower : atX x y e (x w) ≤ y w
  upper : y w ≤ atX x y f (x w)

private structure Gap (x y : V → ℝ) (P : Finset V) (E : Finset (V × V))
    (e f : V × V) (w : V) : Prop where
  lower : e ∈ E
  upper : f ∈ E
  same : e.1 = f.1
  sl : slope x y e < slope x y f
  next : ∀ g ∈ E, e.1 = g.1 → slope x y e < slope x y g → slope x y f ≤ slope x y g
  hit : Inside x y e f w
  first : ∀ z ∈ P, Inside x y e f z → x w ≤ x z

private noncomputable def bit (x y : V → ℝ) (f : V × V) (w : V) : Fin 3 :=
  if y w = atX x y f (x w) then 1 else 0

private lemma separated (a : Gap x y P E e f w) (b : Gap x y P E g h w)
    (apart : atX x y f (x w) ≤ atX x y g (x w)) : bit x y f w ≠ bit x y h w := by
  have touch := a.hit.upper.antisymm (apart.trans b.hit.lower)
  have other := touch.trans_lt (apart.trans_lt (strict b.same b.sl b.hit.after))
  rw [bit,bit,ite_eq_left touch,ite_eq_right other.ne]
  decide

/-- A later gap starts outside the first one and cannot pass through a side. -/
private lemma later (free : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ¬ Cross x y e f)
    (ends : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ x e.1 < x e.2)
    (a : Gap x y P E e f w) (b : Gap x y P E g h w) (lt : x e.1 < x g.1) :
    bit x y f w ≠ bit x y h w := by
  have mid := b.hit.after
  have outside : ¬ Inside x y e f g.1 :=
    fun hit => mid.not_ge (a.first _ (ends _ b.lower).1 hit)
  by_cases low : atX x y e (x g.1) ≤ y g.1
  · have high : atX x y f (x g.1) < y g.1 :=
      lt_of_not_ge fun le => outside ⟨lt,mid.le.trans a.hit.left,mid.le.trans a.hit.right,low,le⟩
    have ne : f ≠ g := fun eq => lt.ne (by rw [a.same,eq])
    apply separated a b
    refine preserve (free f a.upper g b.lower ne) (a := x g.1) (by rw [← a.same]; exact lt.le)
      le_rfl a.hit.right b.hit.left mid ?_
    rw [start]
    exact high
  · have ne : h ≠ e := fun eq => lt.ne (by rw [b.same,eq])
    apply Ne.symm
    apply separated b a
    refine preserve (free h b.upper e a.lower ne) (a := x g.1) (by rw [b.same])
      lt.le b.hit.right a.hit.left mid ?_
    rw [b.same,start,← b.same]
    exact lt_of_not_ge low

private lemma unique_gap (inj : Function.Injective x)
    (free : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ¬ Cross x y e f)
    (ends : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ x e.1 < x e.2)
    (a : Gap x y P E e f w) (b : Gap x y P E g h w)
    (eq : bit x y f w = bit x y h w) : e = g := by
  rcases lt_trichotomy (x e.1) (x g.1) with lt|same|gt
  · exact (later free ends a b lt eq).elim
  · have origin := inj same
    rcases lt_trichotomy (slope x y e) (slope x y g) with sl|sl|sl
    · have aux := a.next g b.lower origin sl
      exact (separated a b (ordered (a.same.symm.trans origin) aux
        (by rw [← a.same]; exact a.hit.after)) eq).elim
    · exact same_slope free ends a.lower b.lower origin sl
    · have aux := b.next e a.lower origin.symm sl
      exact (separated b a (ordered (b.same.symm.trans origin.symm) aux
        (by rw [← b.same]; exact b.hit.after)) eq.symm).elim
  · exact (later free ends b a gt eq.symm).elim

private def Charge (x y : V → ℝ) (P : Finset V) (E : Finset (V × V))
    (e : V × V) (w : V) (i : Fin 3) : Prop :=
  (i = 2 ∧ w = e.1 ∧ ∀ g ∈ E, e.1 = g.1 → slope x y g ≤ slope x y e) ∨
    ∃ f, Gap x y P E e f w ∧ i = bit x y f w

private lemma charge (ends : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ x e.1 < x e.2)
    (he : e ∈ E) : ∃ w ∈ P, ∃ i, Charge x y P E e w i := by
  classical
  let above := E.filter fun f => e.1 = f.1 ∧ slope x y e < slope x y f
  by_cases some : above.Nonempty
  · obtain ⟨f,hf,minimal⟩ := above.exists_min_image (slope x y) some
    obtain ⟨hf',same,sl⟩ := Finset.mem_filter.mp hf
    let candidates := P.filter (Inside x y e f)
    have first := ends e he
    have second := ends f hf'
    have nonempty : candidates.Nonempty := by
      rcases le_total (x e.2) (x f.2) with left|right
      · have step := ordered same sl.le first.2.2
        rw [finish _ _ _ first.2.2] at step
        exact ⟨e.2,Finset.mem_filter.mpr ⟨first.2.1,first.2.2,le_rfl,left,
          (finish _ _ _ first.2.2).le,step⟩⟩
      · have after : x e.1 < x f.2 := by rw [same]; exact second.2.2
        have step := ordered same sl.le after
        rw [finish _ _ _ second.2.2] at step
        exact ⟨f.2,Finset.mem_filter.mpr ⟨second.2.1,after,right,le_rfl,step,
          (finish _ _ _ second.2.2).ge⟩⟩
    obtain ⟨w,hw,least⟩ := candidates.exists_min_image x nonempty
    obtain ⟨hw',hit⟩ := Finset.mem_filter.mp hw
    refine ⟨w,hw',bit x y f w,.inr ⟨f,⟨he,hf',same,sl,?_,hit,?_⟩,rfl⟩⟩
    · exact fun g hg hg' gt => minimal g (Finset.mem_filter.mpr ⟨hg,hg',gt⟩)
    · exact fun z hz inside => least z (Finset.mem_filter.mpr ⟨hz,inside⟩)
  · refine ⟨e.1,(ends e he).1,2,.inl ⟨rfl,rfl,?_⟩⟩
    intro g hg same
    exact le_of_not_gt fun gt => some ⟨g,Finset.mem_filter.mpr ⟨hg,same,gt⟩⟩

private lemma bit_ne (x y : V → ℝ) (f : V × V) (w : V) : bit x y f w ≠ 2 := by
  unfold bit
  split <;> decide

private lemma unique_charge (inj : Function.Injective x)
    (ends : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ x e.1 < x e.2)
    (free : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ¬ Cross x y e f)
    {i : Fin 3} (he : e ∈ E) (hg : g ∈ E)
    (a : Charge x y P E e w i) (b : Charge x y P E g w i) : e = g := by
  rcases a with ⟨top,origin,best⟩|⟨f,ga,id⟩ <;>
    rcases b with ⟨top',origin',best'⟩|⟨h,gb,id'⟩
  · have same := origin.symm.trans origin'
    exact same_slope free ends he hg same
      ((best' _ he same.symm).antisymm (best _ hg same))
  · exact (bit_ne x y h w (id'.symm.trans top)).elim
  · exact (bit_ne x y f w (id.symm.trans top')).elim
  · exact unique_gap inj free ends ga gb (id.symm.trans id')

end Wedge

open Wedge

/-- At most one top edge starts at a vertex. Every gap between consecutive
outgoing edges is recorded at its first point, using two boundary labels. -/
theorem wedge {V : Type} [DecidableEq V] (x y : V → ℝ) (inj : Function.Injective x)
    (P : Finset V) (E : Finset (V × V))
    (ends : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ x e.1 < x e.2)
    (free : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ¬ Cross x y e f) : E.card ≤ 3 * P.card := by
  classical
  have ex (e : E) : ∃ v : P × Fin 3, Charge x y P E e.val v.1.val v.2 := by
    obtain ⟨w,hw,i,ok⟩ := charge ends e.property
    exact ⟨(⟨w,hw⟩,i),ok⟩
  choose code valid using ex
  have hai : Function.Injective code := by
    intro e g eq
    have ok := valid e
    rw [eq] at ok
    exact Subtype.ext (unique_charge inj ends free e.property g.property ok (valid g))
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective code hai
end Profiles
