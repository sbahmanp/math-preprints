import Keep

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

namespace Top
variable {r : ℝ} (b : Skew.Seed r)

lemma upper : b.j<3/8 := by
  have hm : (1+b.j)^2+(r*b.x*b.v-b.u)^2=1+b.v^2 := by
    rw [show 1+b.j=r*b.x+b.u*b.v by linarith only [b.main]]
    linear_combination (1+b.v^2)*b.uunit
  nlinarith only [hm,b.vunit,b.jp,sq_nonneg (r*b.x*b.v-b.u)]

lemma lower (hr : 0<r) : 0<b.j := by
  have hx : b.x<1 := by nlinarith only [b.yp,b.xunit]
  have hl := (mul_le_of_le_one_left b.xp.le b.high).trans_lt hx
  have hp := mul_pos hr b.xp
  apply lt_of_le_of_ne b.jp
  intro h
  have he := b.vunit
  rw [←h] at he
  have hv : b.v=1 := by nlinarith only [he,b.vp]
  have ht : b.u=1-r*b.x := by
    have hc := b.main
    rw [hv] at hc
    linarith only [hc,h]
  have hw := b.uunit
  rw [ht] at hw
  nlinarith only [hw,mul_pos hp (sub_pos.mpr hl)]

lemma bound_x : 1/2<b.y := by
  have hq := (mul_le_of_le_one_left b.jp b.high).trans_lt (upper b)
  have hw : b.t≤1 := by
    nlinarith only [b.wunit,sq_nonneg (r*b.j)]
  by_contra! e
  have hx : 0.86<b.x := by nlinarith only [e,b.yp,b.xunit,b.xp]
  have hs : 0.36<r*b.j := by nlinarith only [b.cross,e,hw,b.yp,hx]
  have ht : b.t<0.94 := by nlinarith only [b.wunit,hs]
  nlinarith only [e,b.yp,b.cross,hx,hq,ht]

lemma lower_x (hr : 0<r) : b.y<b.x := by
  have hl := mul_pos hr (lower b hr)
  have hh := (mul_le_of_le_one_left b.jp b.high).trans_lt b.jl
  have ht : 1-r*b.j<b.t := by
    nlinarith only [b.tp,b.wunit,mul_pos hl (sub_pos.mpr hh),hh]
  have hy : b.y<1 := by nlinarith only [b.xunit,b.xp]
  nlinarith only [b.yp,b.cross,ht,mul_pos hl (sub_pos.mpr hy)]

lemma angle (hr : 0<r) :
    π/6<Real.arcsin b.y ∧ Real.arcsin b.y<π/4 ∧ |Real.arcsin (r* -b.j)|<π/8 := by
  have hv := Real.pi_pos
  have h0 := b.yp
  have ha := b.xunit
  have hc := lower_x b hr
  have hs : (1.4:ℝ)<Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have ht : Real.sqrt 2<1.43 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hh : 3/8<Real.sin (π/8) := by
    rw [Real.sin_pi_div_eight]
    nlinarith only [Real.sq_sqrt (show 0≤2-Real.sqrt 2 by linarith),
      Real.sqrt_nonneg (2-Real.sqrt 2),ht]
  refine ⟨?_,?_,?_⟩
  · rw [←Real.arcsin_sin (x:=π/6) (by linarith) (by linarith),Real.sin_pi_div_six]
    exact Real.arcsin_lt_arcsin (by norm_num) (bound_x b) (by nlinarith only [ha])
  · rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith,by linarith⟩,Real.sin_pi_div_four]
    nlinarith only [ha,h0,hc,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),hs]
  rw [mul_neg,Real.arcsin_neg,abs_neg,abs_of_nonneg
    (Real.arcsin_nonneg.mpr (mul_nonneg hr.le b.jp))]
  rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith,by linarith⟩]
  exact ((mul_le_of_le_one_left b.jp b.high).trans_lt (upper b)).trans hh

lemma free (hr : 0<r) : Free (rescale 0 r b.start) := by
  obtain ⟨hl,ht,hb⟩ := angle b hr
  have h : b.y^2-b.x^2≠0 := by nlinarith only [lower_x b hr,b.yp]
  have hh : r≠0 := hr.ne'
  have hj : b.j≠0 := (lower b hr).ne'
  refine ⟨⟨⟨b.xp,b.tp,by simp [rescale,Skew.Seed.start],by simp [rescale,Skew.Seed.start]⟩,
    Window.standard hl ?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [theta,beta,alpha,gamma,rescale,Skew.Seed.start] at hb ⊢
    linarith
  all_goals try constructor
  all_goals simp [rescale,Skew.Seed.start,delta,lo,hi,h,hh,hj]

end Top

end FHTransfer.Family
#print axioms FHTransfer.Family.Top.upper
#print axioms FHTransfer.Family.Top.lower
#print axioms FHTransfer.Family.Top.bound_x
#print axioms FHTransfer.Family.Top.lower_x
#print axioms FHTransfer.Family.Top.angle
#print axioms FHTransfer.Family.Top.free
