import Eliminate

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

namespace Inner

def center (x : ℝ) : Point := ![x,x,0,1,1,1,1,1]

lemma origin (b : Skew.Seed 0) : b.start=center b.x ∧ 2*b.x^2=1 := by
  have hu : b.u=1 := by
    have h := b.uunit
    nlinarith only [h,b.up]
  have ht : b.t=1 := by nlinarith only [b.wunit,b.tp]
  have he : b.v=1+b.j := by
    have h := b.main
    rw [hu] at h
    linarith
  have hj : b.j=0 := by
    have h := b.vunit
    rw [he] at h
    nlinarith only [h,b.jp]
  have hy : b.y=b.x := by
    have h := b.cross
    rw [ht] at h
    linarith
  refine ⟨by simp [Skew.Seed.start,center,hy,hj,ht,hu,he],?_⟩
  have h := b.xunit
  rw [hy] at h
  linarith

variable {x s : ℝ}

lemma band (hx : 0<x) (he : 2*x^2=1) : 7/10<x ∧ x<71/100 := by
  constructor <;> nlinarith only [hx,he]

lemma sector (hx : 0<x) (he : 2*x^2=1) :
    Sector (physical (0,s) (center x)) := by
  obtain ⟨a,b⟩ := band hx he
  have hp := Real.pi_pos
  have hl : π/6<Real.arcsin x := by
    rw [←Real.arcsin_sin (x:=π/6) (by linarith) (by linarith),Real.sin_pi_div_six]
    exact Real.arcsin_lt_arcsin (by norm_num) (by linarith) (by linarith)
  have hh : Real.arcsin x<π/2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  refine ⟨⟨hx,?_,?_,?_⟩,Window.standard ?_ ?_⟩
  all_goals simp [physical,H,R,theta,alpha,beta,gamma,rescale,center,hl,hh]

def q0 (x s : ℝ) := 2*(1-s-s*x)
def v0 (s : ℝ) := 2*(1-s)

lemma eval (x s : ℝ) :
    denom (0,s) (center x)=2 ∧ num (0,s) (center x)=q0 x s ∧
      auxV (0,s) (center x)=v0 s := by
  simp [num,firstNum,outerL,denom,den,R,H,center,auxV,q0,v0]
  ring

lemma exceptional (hx : 0<x) (he : 2*x^2=1) (hs : s=1/2 ∨ s=2/3) :
    q0 x s≠0 ∧ (q0 x s)^2≠(2*v0 s)^2 ∧
    0<4*x*(q0 x s+v0 s) ∧ (4*x*(q0 x s+v0 s))^2≠(2*v0 s)^2 := by
  obtain ⟨a,b⟩ := band hx he
  simp only [ne_eq,sq_eq_sq_iff_eq_or_eq_neg,not_or,q0,v0]
  rcases hs with rfl|rfl <;> refine ⟨?_,⟨?_,?_⟩,?_,⟨?_,?_⟩⟩ <;>
    linarith only [a,b,he]

lemma passage (hx : 0<x) (he : 2*x^2=1) (hs : s=1/2 ∨ s=2/3) :
    Passage (0,s) (center x) (num (0,s) (center x)) (auxV (0,s) (center x)) := by
  obtain ⟨_,h1,h2⟩ := eval x s
  rw [h1,h2]
  obtain ⟨hn,ht,hp,hc⟩ := exceptional hx he hs
  have hd : drift (physical (0,s) (center x)) (q0 x s) (v0 s)=4*x*(q0 x s+v0 s) := by
    simp [drift,physical,H,R,rescale,center]
    ring
  have hw : factor (physical (0,s) (center x))=2 := by
    change (1:ℝ)*1*(1+1)=2
    norm_num
  refine ⟨⟨sector hx he,hx,hn,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [physical,rescale,center] using ht
  · rwa [hd]
  · rwa [hd,hw]
  · simp [center]
  · simp [center,R]; positivity
  · unfold radial_cross
    rcases hs with rfl|rfl <;> constructor <;> simp [center,H,R] <;> norm_num

lemma patch (hs : s=1/2 ∨ s=2/3) : ∀ᶠ z in 𝓝 ((0:ℝ),s), Solved z := by
  obtain ⟨b⟩ := seed (r:=0) ⟨le_rfl,by norm_num⟩
  obtain ⟨hc,he⟩ := origin b
  apply simple_persist (w:=(0,s)) (p:=b.start)
  · simpa [equations,H,R] using b.root
  · simp only [H,R,zero_mul]
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := Skew.reduce_deriv 0 (p:=b.start) rfl rfl hu
    exact b.kernel h₁ h₂ h₃
  rw [hc]
  have hg := keep_passage (w:=(0,s)) (p:=center b.x)
    num_cont aux_cont (passage b.xp he hs)
  have hden : ∀ᶠ z : Ambient 8 in 𝓝 (((0:ℝ),s),center b.x), 0<denom z.1 z.2 := by
    apply keep_lt continuousAt_const denom_cont.continuousAt
    exact (eval b.x s).1.symm ▸ (show (0:ℝ)<2 by norm_num)
  filter_upwards [hg,hden] with z hz hd h0 r0 ho
  have ht : 0<z.1.1 := by
    have ha : H z.1+R z.1=z.1.1 := by unfold H R;ring
    linarith
  obtain ⟨h1,h2⟩ := normalized (w:=z.1) (p:=z.2) ho hd
  exact from_passage hz h0 r0 ho (div_pos (mul_pos ht r0) hd) h1 h2

end Inner

end FHTransfer.Family
#print axioms FHTransfer.Family.Inner.origin
#print axioms FHTransfer.Family.Inner.band
#print axioms FHTransfer.Family.Inner.sector
#print axioms FHTransfer.Family.Inner.eval
#print axioms FHTransfer.Family.Inner.exceptional
#print axioms FHTransfer.Family.Inner.passage
#print axioms FHTransfer.Family.Inner.patch
