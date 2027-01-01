import Keep

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

namespace Outer
variable {h : ℝ} (a : Skew.Side.Seed h)

lemma diagonal : 1-2*a.x^2=h*a.u := by
  have hc : a.u^2+a.b^2=2*a.u := by
    linear_combination a.turn+((1-h)*a.u-1)*a.scale
  have he : 2*a.x^2=a.u := by
    apply mul_right_cancel₀ a.up.ne'
    linear_combination -a.x^2*hc-(a.x*a.b+a.y*a.u)*a.cross+a.u^2*a.unit
  linear_combination -he-a.scale

lemma identity :
    2*Real.arcsin a.y-π/2=Real.arcsin (h*a.u) := by
  have hx := (sine_coord (show a.y^2+a.x^2=1 by rw [add_comm];exact a.unit) a.xp).2
  have hp := Real.arcsin_pos.mpr a.yp
  have hh := Real.arcsin_le_pi_div_two a.y
  have e : Real.sin (2*Real.arcsin a.y-π/2)=h*a.u := by
    rw [Real.sin_sub_pi_div_two,Real.cos_two_mul,hx]
    linarith only [diagonal a]
  rw [←e,Real.arcsin_sin (by linarith) (by linarith)]

lemma bound (hl : 0≤h) (hh : h≤2/5) :
    Real.arcsin (h*a.u)<π/10 := by
  have hp := Real.pi_pos
  have hu := a.up
  have hq : h*a.u≤2/7 := by nlinarith only [hh,hu,a.scale]
  have hn : 0≤h*a.u := by positivity
  have he := (sine_coord (show (h*a.u)^2+a.b^2=1 by rw [mul_pow]; exact a.turn) a.bp).2
  have hs : Real.sqrt 5<9/4 := by nlinarith only [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
  have hk : Real.cos (π/5)<Real.cos (2*Real.arcsin (h*a.u)) := by
    rw [Real.cos_pi_div_five,Real.cos_two_mul,he]
    nlinarith only [hs,hq,hn,a.turn,sq_nonneg (h*a.u)]
  by_contra! e
  exact hk.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
    (by linarith only [Real.arcsin_le_pi_div_two (h*a.u)]) (by linarith))

lemma window (hl : 0≤h) (hh : h≤2/5) :
    Window (Real.arcsin a.y) 0 (Real.arcsin (h*a.u)) 0 := by
  have hw := identity a
  have he := bound a hl hh
  have hn := Real.arcsin_nonneg.mpr (mul_nonneg hl a.up.le)
  have hp := Real.pi_pos
  apply Window.standard
  · linarith
  rw [abs_zero,abs_of_nonneg hn]
  linarith

lemma wide (hh : h∈Set.Icc (1/2:ℝ) (3/5)) :
    Window (Real.arcsin a.y) 0 (Real.arcsin (h*a.u)) 0 := by
  have hp := Real.pi_pos
  have hu := a.up
  have h1 : 1/3≤h*a.u := by nlinarith only [hu,a.scale,hh.1]
  have h2 : h*a.u≤3/8 := by nlinarith only [hu,a.scale,hh.2]
  have hn := Real.arcsin_nonneg.mpr (show 0≤h*a.u by linarith)
  have hl : Real.arcsin (h*a.u)<π/6 := by
    rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith,by linarith⟩,Real.sin_pi_div_six]
    linarith
  have he := (sine_coord (show (h*a.u)^2+a.b^2=1 by rw [mul_pow]; exact a.turn) a.bp).2
  have hs : 11/5<Real.sqrt 5 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num),Real.sqrt_nonneg 5]
  have hm : Real.cos (2*Real.arcsin (h*a.u)) < Real.cos (π/5) := by
    rw [Real.cos_pi_div_five,Real.cos_two_mul,he]
    nlinarith only [hs,h1,a.turn]
  have ht : π/10<Real.arcsin (h*a.u) := by
    by_contra! e
    exact hm.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith) (by linarith))
  have hi := identity a
  refine ⟨?_,?_,?_,Or.inr ?_⟩ <;> (try simp only [abs_zero,abs_of_nonneg hn]) <;> linarith

lemma sector (hl : 0≤h) (hh : h≤2/5 ∨ h∈Set.Icc (1/2:ℝ) (3/5)) : Sector (rescale h 0 (base a)) := by
  refine ⟨⟨a.xp,by simp [rescale,base],a.bp,by simp [rescale,base]⟩,?_⟩
  rcases hh with h1|h1
  · simpa [theta,beta,alpha,gamma,rescale,base] using window a hl h1
  simpa [theta,beta,alpha,gamma,rescale,base] using wide a h1

lemma at_zero (a : Skew.Side.Seed 0) :
    a.u=1 ∧ a.b=1 ∧ a.y=a.x ∧ 2*a.x^2=1 := by
  have h : a.u=1 := by simpa using a.scale
  have e : a.b=1 := by nlinarith only [a.turn,a.bp]
  have x : a.y=a.x := by simpa [h,e] using a.cross
  exact ⟨h,e,x,by linarith only [diagonal a]⟩

end Outer

end FHTransfer.Family
#print axioms FHTransfer.Family.Outer.diagonal
#print axioms FHTransfer.Family.Outer.identity
#print axioms FHTransfer.Family.Outer.bound
#print axioms FHTransfer.Family.Outer.window
#print axioms FHTransfer.Family.Outer.sector
#print axioms FHTransfer.Family.Outer.at_zero
