import Increment

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 3600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {h r : ℝ} {p : Point} (a : Side.Seed h)

def Tests (h r : ℝ) (p : Point) : Prop :=
  let w := rescale h r p
  Peak w ∧ Sector w ∧ hi w^2≠w 6^2 ∧
  Cross (w 2) (w 4) (w 5) (w 6) (w 7) (w 4*w 6) ∧
  p 2≠0 ∧ p 2^2≠(2*(h*p 6)*w 7)^2 ∧
  drift w (p 2) (h*p 6)^2≠(factor w*(h*p 6))^2

lemma Tests.free (ht : Tests h r p) (he : system h r p=0) (hr : r≠0) :
    Free (rescale h r p) := by
  obtain ⟨hp,hs,hh,hc,hz,hq,hd⟩ := ht
  have hw := divided (circles he) (show last _=0 from congrFun he 7)
    (show rescale h r p 2=r*p 2 from rfl)
    (show rescale h r p 6=r*(h*p 6) from mul_assoc _ _ _)
  have hv : rescale h r p 6=r*(h*p 6) := mul_assoc _ _ _
  have hx : rescale h r p 2=r*p 2 := rfl
  refine ⟨hs,(fun e => hp.pos.ne' (by rw [e];norm_num)),?_,hh,mul_ne_zero hr hz,?_,hc⟩
  · intro e
    apply hd
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    rw [←mul_pow,←hw,mul_pow,e,hv];ring
  intro e
  apply hq
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [hx,hv] at e
  linear_combination e

lemma signed_sector (hl : -(1/3:ℝ)<h) (hm : h≤2/5) : Sector (center a) := by
  rcases le_or_gt 0 h with hp|hp
  · rw [←side_value a false]
    exact Outer.sector a hp (Or.inl hm)
  have hneg : h*a.u<0 := mul_neg_of_neg_of_pos hp a.up
  have hz := side_small a hl hm
  rw [abs_of_neg hp] at hz
  have ht : Real.arcsin (h*a.u)≤0 := by
    simpa using Real.arcsin_le_arcsin hneg.le
  have hx : -(π/6)<Real.arcsin (h*a.u) := by
    have hu : Real.arcsin (-(h*a.u))<π/6 := by
      rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,
        Real.sin_pi_div_six]
      linarith
    rw [Real.arcsin_neg] at hu
    linarith
  have hw := Outer.identity a
  have hg : Window (Real.arcsin a.y) 0 (Real.arcsin (h*a.u)) 0 := by
    apply Window.standard
    · linarith
    rw [abs_zero,abs_of_nonpos ht]
    linarith
  refine ⟨⟨a.xp,by simp [center],a.bp,by simp [center]⟩,?_⟩
  simpa [theta,beta,alpha,gamma,center] using hg

lemma inner_large (hh : h≠0) (hl : -(1/3:ℝ)<h) (hm : h≤2/5) :
    drift (center a) h h^2≠(factor (center a)*h)^2 := by
  have hb : -(1/2:ℝ)<h*a.u := by
    have ht := side_small a hl hm
    rw [←abs_of_pos a.up,←abs_mul,abs_lt] at ht
    exact ht.1
  have hy : 1/2<a.y := by nlinarith only [a.yp,a.unit,side_delta a,hb]
  have hu : 1/2<a.u := by nlinarith only [a.up,a.scale,hm]
  have hv : 1<4*a.y*a.u := by nlinarith only [hy,hu]
  have hx : drift (center a) h h=(factor (center a)*h)*(4*a.y*a.u) := by
    rw [center_drift]
    have h1 : h+h-2*h*a.u*h=2*h*a.u := by linear_combination -2*h*a.scale
    rw [h1]
    simp [factor,center]
    ring
  rw [hx,mul_pow]
  have hne : (factor (center a)*h)^2≠0 := by
    exact pow_ne_zero _ (mul_ne_zero (factor_pos (signed_sector a hl hm).toUpright).ne' hh)
  intro hq
  have ht : (4*a.y*a.u)^2=1 := mul_left_cancel₀ hne (hq.trans (mul_one _).symm)
  nlinarith only [ht,hv]

lemma starts_clear (hh : h≠0) (hl : -(1/3:ℝ)<h) (hm : h≤2/5) (i : Bool) :
    Tests h 0 (start a i) := by
  dsimp only [Tests]
  rw [side_value]
  refine ⟨side_peak a hh hl hm,signed_sector a hl hm,side_hi a hh,side_cross a hh,?_,?_,?_⟩
  · cases i <;> simp [start,Outer.base,Side.Seed.start,hh]
  · cases i <;> simp [start,Outer.base,Side.Seed.start,center]
    nlinarith only [sq_pos_of_ne_zero hh]
  cases i
  · simp [start,Outer.base,center_drift,a.bp.ne',a.yp.ne']
  change drift (center a) h (h*1)^2≠(factor (center a)*(h*1))^2
  rw [mul_one]
  exact inner_large a hh hl hm

end FHTransfer.Branches
#print axioms FHTransfer.Branches.Tests.free
#print axioms FHTransfer.Branches.signed_sector
#print axioms FHTransfer.Branches.inner_large
#print axioms FHTransfer.Branches.starts_clear
