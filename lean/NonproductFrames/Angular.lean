import JDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

/-- The four interior arguments modulo π, with zero adjoined to treat pairs. -/
def Offset (A C w : ℝ) := w=0 ∨ w=A+C ∨ w=A-C ∨ w= -(A+C) ∨ w= -(A-C)

variable {T B A C u v w : ℝ}

lemma Offset.opp (h : Offset A C u) : Offset A C (-u) := by
  unfold Offset at *
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp

lemma Offset.bounds (h : Offset A C u) :
    -(|A|+|C|)≤u ∧ u≤|A|+|C| := by
  have ha := le_abs_self A
  have ha' := neg_le_abs A
  have hc := le_abs_self C
  have hc' := neg_le_abs C
  rcases h with rfl|rfl|rfl|rfl|rfl <;> constructor <;> linarith

lemma offset_zero : Offset A C 0 := Or.inl rfl

def SignPair (t w : ℝ) := w=t ∨ w= -t

lemma SignPair.opp {t : ℝ} (h : SignPair t u) : SignPair t (-u) := by
  rcases h with rfl|rfl <;> simp [SignPair]

def Angle (T B A C w : ℝ) :=
  SignPair T w ∨ SignPair (π/2-B) w ∨ Offset A C w

lemma Angle.opp (h : Angle T B A C u) : Angle T B A C (-u) := by
  rcases h with h|h|h
  · exact Or.inl h.opp
  · exact Or.inr (Or.inl h.opp)
  exact Or.inr (Or.inr h.opp)

structure Window (T B A C : ℝ) : Prop where
  low : π/6<T
  high : T+2*|B|+|A|+2*|C|<π/2
  span : |B|+|A|+|C|<π/6
  gap : T+2*(|A|+|C|)<π/2 ∨ π/2<T+2*(A-|C|)

lemma Window.standard (l : π/6<T) (h : T+2*(|B|+|A|+|C|)<π/2) :
    Window T B A C := by
  have a := abs_nonneg A
  have b := abs_nonneg B
  refine ⟨l,?_,?_,Or.inl ?_⟩ <;> linarith

structure Regular (T B A C : ℝ) : Prop extends Window T B A C where
  jump : ∀ u, Offset A C u → 2*T-π/2≠u
  avoid : ∀ u v, Offset A C u → Offset A C v → B≠u+v

def Visible (x : ℝ) := Real.cos x≠0

lemma Visible.change {x y : ℝ} (h : Visible x) (e : y=x) : Visible y := e.symm ▸ h

lemma Visible.negate {x y : ℝ} (h : Visible x) (e : y= -x) : Visible y := by
  simpa only [e,Visible,Real.cos_neg] using h

lemma small {x : ℝ} (l : -(π/2)<x) (h : x<π/2) : Visible x :=
  (Real.cos_pos_of_mem_Ioo ⟨l,h⟩).ne'

lemma large {x : ℝ} (l : π/2<x) (h : x<π+π/2) : Visible x :=
  (Real.cos_neg_of_pi_div_two_lt_of_lt l h).ne

lemma off {x : ℝ} (l : -π<x) (h : x<π) (e : x≠0) : Real.sin x≠0 := by
  rcases lt_or_gt_of_ne e with a|a
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt a l).ne
  exact (Real.sin_pos_of_pos_of_lt_pi a h).ne'

lemma edge {x : ℝ} (l : -(π/2)<x) (h : x<π+π/2) (e : x≠π/2) : Visible x := by
  rcases lt_or_gt_of_ne e with a|a
  · exact small l a
  exact large a h

lemma Visible.shift {x y : ℝ} (h : Visible x) (e : y=x+π) : Visible y := by
  simpa only [e,Visible,Real.cos_add_pi,ne_eq,neg_eq_zero] using h

namespace Regular
variable (f : Regular T B A C)

include f

lemma basic : 0<T ∧ T<π/2 ∧ -(π/6)<B ∧ B<π/6 ∧ |A|+|C|+|B|<π/6 := by
  have h := f.high
  have s := f.span
  have e := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have ha := abs_nonneg A
  have hc := abs_nonneg C
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma z0 : B≠0 := by simpa using f.avoid 0 0 offset_zero offset_zero

lemma t0 : 2*T-π/2≠0 := f.jump 0 offset_zero

lemma z1 (hu : Offset A C u) : B≠u := by simpa using f.avoid u 0 hu offset_zero

lemma triple_t (hu : SignPair T u) (hv : SignPair T v) (hw : SignPair T w) :
    Visible (u+v+w) := by
  obtain ⟨h1,h2,_⟩ := f.basic
  have h3 := f.low
  have h4 := Real.pi_pos
  have x : Visible T := small (by linarith) h2
  have y : Visible (3*T) := large (by linarith) (by linarith)
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  all_goals first | exact x.change (by ring1) | exact x.negate (by ring1) |
    exact y.change (by ring1) | exact y.negate (by ring1)

lemma triple_z (hu : SignPair (π/2-B) u) (hv : SignPair (π/2-B) v)
    (hw : SignPair (π/2-B) w) : Visible (u+v+w) := by
  obtain ⟨_,_,l,h,_⟩ := f.basic
  have hp := Real.pi_pos
  have x : Visible (π/2-B) := edge (by linarith) (by linarith) (by intro e; apply f.z0; linarith)
  have p : Visible (π/2-3*B) := edge (by linarith) (by linarith) (by intro e; apply f.z0; linarith)
  have y : Visible (3*(π/2-B)) := p.shift (by ring)
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  all_goals first | exact x.change (by ring1) | exact x.negate (by ring1) |
    exact y.change (by ring1) | exact y.negate (by ring1)
end Regular

end FHTransfer.Family
#print axioms FHTransfer.Family.Regular.triple_t
#print axioms FHTransfer.Family.Regular.triple_z
