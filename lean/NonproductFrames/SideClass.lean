import SignedScale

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


variable {h : ℝ} {p : Point}

lemma at_side (hp : Normal h 0 p) : p 3=1 ∧ p 7=1 ∧
    p 0^2+p 1^2=1 ∧ h^2*p 4^2+p 5^2=1 ∧
    ((1+h)*p 4-1)*((1-h)*p 4+1)=0 ∧
    p 1*(1-h*p 4)=p 0*p 5 ∧
    p 2^2+(1-h^2)*p 6^2=1 ∧
    2*p 4*p 6*(p 2-h*p 6)=0 := by
  have ht := (circles hp.1).w
  have hw := (circles hp.1).c
  simp [rescale] at ht hw
  have ht' : p 3=1 := ht.resolve_right (by linarith only [hp.2.2.1])
  have hw' : p 7=1 := hw.resolve_right (by linarith only [hp.2.2.2.2])
  have ha := hp.1
  rw [Side.at_limit h ht' hw'] at ha
  have h0 := congrFun ha 0
  have h2 := congrFun ha 2
  have h4 := congrFun ha 4
  have h5 := congrFun ha 5
  have h6 := congrFun ha 6
  have h7 := congrFun ha 7
  simp [Side.lead] at h0 h2 h4 h5 h6 h7
  refine ⟨ht',hw',?_,?_,?_,?_,?_,?_⟩
  · linear_combination h0
  · linear_combination h2
  · linear_combination h5+h2
  · linear_combination h7
  · linear_combination h4-(1-h^2)*(p 6^2-1)*h2
  linear_combination h6-(p 6^2-1)*h5

lemma signed_match (d : Data h) (hp : Normal h 0 p) :
    ∃ s : Bool, neg s (p 4)=(d s).u := by
  have he := (at_side hp).2.2.2.2.1
  rcases mul_eq_zero.mp he with h1|h1
  · refine ⟨false,?_⟩
    have hs := (d false).scale
    simp only [neg,Bool.false_eq_true,if_false] at hs ⊢
    linear_combination (d false).u*h1-p 4*hs
  refine ⟨true,?_⟩
  have hs := (d true).scale
  simp only [neg,if_true] at hs ⊢
  linear_combination -(d true).u*h1+p 4*hs

lemma match_pair (a : Side.Seed h) (hp : Normal h 0 p) (hu : p 4=a.u) :
    p 0=a.x ∧ p 1=a.y ∧ p 5=a.b := by
  obtain ⟨_,_,hx,hb,_,hy,_⟩ := at_side hp
  rw [hu] at hb hy
  have he : p 5=a.b := by nlinarith only [hb,a.turn,hp.2.2.2.1,a.bp]
  rw [he] at hy
  have hd : p 1*a.u=p 0*a.b := by linear_combination hy+p 1*a.scale
  have hl : 0<a.u^2+a.b^2 := by have := a.up;positivity
  have hm : p 0^2=a.x^2 := by
    apply mul_left_cancel₀ hl.ne'
    linear_combination a.u^2*(hx-a.unit) -
      (p 1*a.u+p 0*a.b)*hd+(a.y*a.u+a.x*a.b)*a.cross
  have hn : p 0=a.x := by nlinarith only [hm,hp.2.1,a.xp]
  rw [hn,←a.cross] at hd
  exact ⟨hn,mul_right_cancel₀ a.up.ne' hd,he⟩

lemma signed_modes (a : Side.Seed h) (hp : Normal h 0 p) (hu : p 4=a.u) :
    ∃ e i : Bool, adjust false e p=start a i := by
  obtain ⟨ht,hw,_,_,_,_,hr,hv⟩ := at_side hp
  obtain ⟨hx,hy,hb⟩ := match_pair a hp hu
  have he : p 6=0 ∨ p 2=h*p 6 := by
    rw [hu,mul_assoc,mul_assoc] at hv
    have ha := (mul_eq_zero.mp hv).resolve_left (by norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left a.up.ne')).imp_right sub_eq_zero.mp
  rcases he with h0|h0
  · rw [h0] at hr
    have hs : p 2^2=1^2 := by simpa using hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1|h1
    · exact ⟨false,false,by simp [adjust,start,neg,Outer.base,hx,hy,h1,ht,hu,hb,h0,hw]⟩
    exact ⟨true,false,by simp [adjust,start,neg,Outer.base,hx,hy,h1,ht,hu,hb,h0,hw]⟩
  rw [h0] at hr
  have hs : p 6^2=1^2 := by linear_combination hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h1|h1
  · exact ⟨false,true,by simp [adjust,start,neg,Side.Seed.start,hx,hy,h1,ht,hu,hb,h0,hw]⟩
  exact ⟨true,true,by simp [adjust,start,neg,Side.Seed.start,hx,hy,h1,ht,hu,hb,h0,hw]⟩

theorem centers (d : Data h) (hp : Normal h 0 p) :
    ∃ s e i : Bool, adjust s e p=start (d s) i := by
  obtain ⟨s,hs⟩ := signed_match d hp
  have hm : Normal (neg s h) 0 (adjust s false p) := normalized hp s false
  obtain ⟨e,i,he⟩ := signed_modes (d s) hm hs
  refine ⟨s,e,i,?_⟩
  rw [←he]
  cases s <;> cases e <;> simp [adjust,neg]

end FHTransfer.Branches
#print axioms FHTransfer.Branches.at_side
#print axioms FHTransfer.Branches.signed_match
#print axioms FHTransfer.Branches.match_pair
#print axioms FHTransfer.Branches.signed_modes
#print axioms FHTransfer.Branches.centers
