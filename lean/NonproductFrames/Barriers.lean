import Waves

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Validation.Example

/-- Sine tests in homogeneous form. In the physical variables e=a*c.
When rescaling z,a,c the product e keeps its physical value. -/
structure Cross (z a b c d e : ℝ) : Prop where
  left : z^2≠(a*d+b*c)^2
  right : z^2≠(a*d-b*c)^2
  middle : z^2≠(2*a*b)^2
  twiceL : z^2≠(2*(a*d+b*c)*(b*d-e))^2
  twiceR : z^2≠(2*(a*d-b*c)*(b*d+e))^2

lemma Cross.scale {z a b c d e s : ℝ} (h : Cross z a b c d e) (hs : s≠0) :
    Cross (s*z) (s*a) b (s*c) d e := by
  have m : s^2≠0 := pow_ne_zero _ hs
  constructor
  · intro g; apply h.left; apply mul_left_cancel₀ m; linear_combination g
  · intro g; apply h.right; apply mul_left_cancel₀ m; linear_combination g
  · intro g; apply h.middle; apply mul_left_cancel₀ m; linear_combination g
  · intro g; apply h.twiceL; apply mul_left_cancel₀ m; linear_combination g
  · intro g; apply h.twiceR; apply mul_left_cancel₀ m; linear_combination g

def delta (p : Point) := p 1^2-p 0^2
def lo (p : Point) := p 5*delta p-2*p 0*p 1*p 4
def hi (p : Point) := p 5*delta p+2*p 0*p 1*p 4

structure Sector (p : Point) : Prop extends Upright p where
  window : Window (theta p) (beta p) (alpha p) (gamma p)

structure Free (p : Point) : Prop extends Sector p where
  diag : delta p≠0
  low : lo p^2≠p 6^2
  high : hi p^2≠p 6^2
  axial : p 2≠0
  twice : p 2^2≠(2*p 6*p 7)^2
  cross : Cross (p 2) (p 4) (p 5) (p 6) (p 7) (p 4*p 6)

variable {p : Point}

lemma Free.jump (f : Free p) (hu : UnitPairs p) (q : ℝ)
    (hq : Offset (alpha p) (gamma p) q) : 2*theta p-π/2≠q := by
  obtain ⟨xs,xc⟩ := sine_coord (show p 1^2+p 0^2=1 by rw [add_comm];exact hu.x) f.x
  obtain ⟨as',ac⟩ := sine_coord hu.a f.b
  obtain ⟨cs,cc⟩ := sine_coord hu.c f.d
  have h : Real.sin (2*theta p-π/2)=delta p := by
    rw [Real.sin_sub_pi_div_two,Real.cos_two_mul,theta,xc,delta]
    linear_combination -hu.x
  have hc : Real.cos (2*theta p-π/2)=2*p 0*p 1 := by
    rw [Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,Real.sin_two_mul,theta,xs,xc]
    ring
  have l : Real.sin (2*theta p-π/2-alpha p)=lo p := by
    rw [Real.sin_sub,h,hc,alpha,as',ac,lo];ring
  have u : Real.sin (2*theta p-π/2+alpha p)=hi p := by
    rw [Real.sin_add,h,hc,alpha,as',ac,hi];ring
  have cg : Real.sin (gamma p)=p 6 := cs
  intro e
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · apply f.diag; rw [←h,e,Real.sin_zero]
  · apply f.low; rw [←l,e,add_sub_cancel_left,cg]
  · apply f.low; rw [←l,e,show alpha p-gamma p-alpha p= -gamma p by ring,Real.sin_neg,cg,neg_sq]
  · apply f.high; rw [←u,e,show -(alpha p+gamma p)+alpha p= -gamma p by ring,Real.sin_neg,cg,neg_sq]
  · apply f.high; rw [←u,e,show -(alpha p-gamma p)+alpha p=gamma p by ring,cg]

lemma Free.avoid (f : Free p) (hu : UnitPairs p) (q w : ℝ)
    (hq : Offset (alpha p) (gamma p) q) (hw : Offset (alpha p) (gamma p) w) :
    beta p≠q+w := by
  obtain ⟨zs,_⟩ := sine_coord hu.w f.t
  obtain ⟨as',ac⟩ := sine_coord hu.a f.b
  obtain ⟨cs,cc⟩ := sine_coord hu.c f.d
  have hs : Real.sin (beta p)=p 2 := zs
  have lp : p 2^2≠Real.sin (alpha p+gamma p)^2 := by
    rw [Real.sin_add,alpha,gamma,as',ac,cs,cc]
    exact f.cross.left
  have lm : p 2^2≠Real.sin (alpha p-gamma p)^2 := by
    rw [Real.sin_sub,alpha,gamma,as',ac,cs,cc]
    exact f.cross.right
  have da : p 2^2≠Real.sin (2*alpha p)^2 := by
    rw [Real.sin_two_mul,alpha,as',ac]
    exact f.cross.middle
  have dc : p 2^2≠Real.sin (2*gamma p)^2 := by
    rw [Real.sin_two_mul,gamma,cs,cc]
    exact f.twice
  have dp : p 2^2≠Real.sin (2*(alpha p+gamma p))^2 := by
    rw [Real.sin_two_mul,Real.sin_add,Real.cos_add,alpha,gamma,as',ac,cs,cc]
    exact f.cross.twiceL
  have dm : p 2^2≠Real.sin (2*(alpha p-gamma p))^2 := by
    rw [Real.sin_two_mul,Real.sin_sub,Real.cos_sub,alpha,gamma,as',ac,cs,cc]
    exact f.cross.twiceR
  intro e
  have pass (y : ℝ) (h : p 2^2≠Real.sin y^2) (he : beta p=y) : False := by
    apply h; rw [←he,hs]
  have fail (y : ℝ) (h : p 2^2≠Real.sin y^2) (he : beta p= -y) : False := by
    apply h; rw [←hs,he,Real.sin_neg,neg_sq]
  have same (he : beta p=0) : False := by apply f.axial; rw [←hs,he,Real.sin_zero]
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact same (by linarith only [e])
  · exact pass _ lp (by linarith only [e])
  · exact pass _ lm (by linarith only [e])
  · exact fail _ lp (by linarith only [e])
  · exact fail _ lm (by linarith only [e])
  · exact pass _ lp (by linarith only [e])
  · exact pass _ dp (by linarith only [e])
  · exact pass _ da (by linarith only [e])
  · exact same (by linarith only [e])
  · exact pass _ dc (by linarith only [e])
  · exact pass _ lm (by linarith only [e])
  · exact pass _ da (by linarith only [e])
  · exact pass _ dm (by linarith only [e])
  · exact fail _ dc (by linarith only [e])
  · exact same (by linarith only [e])
  · exact fail _ lp (by linarith only [e])
  · exact same (by linarith only [e])
  · exact fail _ dc (by linarith only [e])
  · exact fail _ dp (by linarith only [e])
  · exact fail _ da (by linarith only [e])
  · exact fail _ lm (by linarith only [e])
  · exact pass _ dc (by linarith only [e])
  · exact same (by linarith only [e])
  · exact fail _ da (by linarith only [e])
  · exact fail _ dm (by linarith only [e])

theorem Free.separated (f : Free p) (hu : UnitPairs p) : Separated (palette p) :=
  angles_separate hu f.toUpright ⟨f.window,f.jump hu,f.avoid hu⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.Cross.scale
#print axioms FHTransfer.Family.Free.jump
#print axioms FHTransfer.Family.Free.avoid
#print axioms FHTransfer.Family.Free.separated
