import Faithful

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


variable {h : ℝ} (a : Side.Seed h)

lemma inner_simple (u : Point)
    (hd : HasDerivAt (fun t => system h 0 (path (a.start) u t)) 0 0) : u=0 := by
  obtain ⟨e3,e7,hs⟩ := Side.reduce_deriv h (p:=a.start) rfl rfl hd
  have h0 := congrFun hs 0
  have h2 := congrFun hs 2
  have h4 := congrFun hs 4
  have h5 := congrFun hs 5
  have h6 := congrFun hs 6
  have h7 := congrFun hs 7
  simp [Side.slope,Side.Seed.start] at h0 h2 h4 h5 h6 h7
  have e4 : u 4=0 := by
    linear_combination (h2+h5)/2-(1-h)*u 4*a.scale
  have e5 : u 5=0 := by
    apply mul_left_cancel₀ a.bp.ne'
    linear_combination h2/2-h^2*a.u*e4
  have he : u 2-h*u 6=0 := by
    apply mul_left_cancel₀ a.up.ne'
    linear_combination h6/2-u 6*a.main
  have e6 : u 6=0 := by
    linear_combination h4/2-h*he-(1-h^2)*u 6*a.turn
  have e2 : u 2=0 := by linear_combination he+h*e6
  have hk : a.u*u 1-a.b*u 0=0 := by
    linear_combination h7+u 1*a.scale+a.x*e5+a.y*h*e4
  have hm : 0<a.x*a.u+a.y*a.b := add_pos (mul_pos a.xp a.up) (mul_pos a.yp a.bp)
  have e0 : u 0=0 := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination a.u*h0/2-a.y*hk
  have e1 : u 1=0 := by
    apply mul_left_cancel₀ a.yp.ne'
    linear_combination h0/2-a.x*e0
  funext i
  fin_cases i <;> simp [*]



lemma side_delta : a.y^2-a.x^2=h*a.u := by
  linear_combination a.unit+Outer.diagonal a

lemma side_width : 2*a.x*a.y=a.b := by
  have hc : (a.y^2-a.x^2)^2+(2*a.x*a.y)^2=1 := by
    linear_combination (a.x^2+a.y^2+1)*a.unit
  rw [side_delta a,mul_pow] at hc
  nlinarith only [hc,a.turn,mul_pos a.xp a.yp,a.bp]

theorem signed_seed (hl : -(1/3:ℝ)<h) : Nonempty (Side.Seed h) := by
  have hr : 0<1+2*h := by linarith
  have hs : 0<1+h := by linarith
  have ht : 0<2+2*h := by linarith
  let u := 1/(1+h)
  let q := Real.sqrt (1+2*h)
  let a := Real.sqrt (2+2*h)
  have hp : 0<u := by unfold u;exact one_div_pos.mpr hs
  have hq : 0<q := Real.sqrt_pos.mpr hr
  have ha : 0<a := Real.sqrt_pos.mpr ht
  have he : (1+h)*u=1 := mul_one_div_cancel hs.ne'
  have hq' : q^2=1+2*h := Real.sq_sqrt hr.le
  have ha' : a^2=2+2*h := Real.sq_sqrt ht.le
  refine ⟨⟨1/a,q/a,u,q*u,by positivity,by positivity,hp,by positivity,he,?_,?_,?_⟩⟩
  · rw [div_pow,div_pow,ha',hq']
    field_simp
    ring
  · rw [mul_pow,hq']
    linear_combination ((1+h)*u+1)*he
  · ring


lemma side_small (hl : -(1/3:ℝ)<h) (hm : h≤2/5) : |h| *a.u<1/2 := by
  rw [←abs_of_pos a.up,←abs_mul,abs_lt]
  constructor <;> nlinarith only [hl,hm,a.scale,a.up]

def start (a : Side.Seed h) (i : Bool) : Point := if i then a.start else Outer.base a

lemma start_root (i : Bool) : system h 0 (start a i)=0 := by
  cases i
  · exact Outer.root a
  exact a.root

lemma start_simple (i : Bool) (u : Point)
    (hd : HasDerivAt (fun t => system h 0 (path (start a i) u t)) 0 0) : u=0 := by
  cases i
  · exact Outer.simple a u hd
  exact inner_simple a u hd

def center (a : Side.Seed h) : Point := ![a.x,a.y,0,1,h*a.u,a.b,0,1]

lemma side_value (i : Bool) : rescale h 0 (start a i)=center a := by
  cases i <;> simp [start,rescale,center,Side.Seed.start,Outer.base]

lemma side_peak (hh : h≠0) (hl : -(1/3:ℝ)<h) (hm : h≤2/5) : Peak (center a) := by
  have hd := side_delta a
  have he := side_width a
  have ht := side_small a hl hm
  have hb := a.bp
  have h2 : 2*(|h| *a.u)*a.b<a.b := by nlinarith only [ht,hb]
  have hu := a.up.ne'
  constructor <;> simp [center,Family.delta,width,hd,he,abs_of_pos hb,abs_of_pos a.up]
  all_goals first | assumption | linarith only [h2] | exact sq_pos_of_ne_zero (mul_ne_zero hh hu)

lemma side_hi (hh : h≠0) : hi (center a)^2≠(center a 6)^2 := by
  have ha : hi (center a)=2*h*a.u*a.b := by
    simp [hi,Family.delta,center,side_delta,side_width]
    ring
  rw [ha]
  simp [center,hh,a.up.ne',a.bp.ne']

lemma side_cross (hh : h≠0) : Cross (center a 2) (center a 4) (center a 5) (center a 6)
    (center a 7) (center a 4*center a 6) := by
  have hu := a.up.ne'
  have hb := a.bp.ne'
  constructor <;> simp [center,eq_comm (a:=(0:ℝ)),hh,hu,hb]

end FHTransfer.Branches
#print axioms FHTransfer.Branches.inner_simple
#print axioms FHTransfer.Branches.side_delta
#print axioms FHTransfer.Branches.side_width
#print axioms FHTransfer.Branches.signed_seed
#print axioms FHTransfer.Branches.side_small
#print axioms FHTransfer.Branches.start_root
#print axioms FHTransfer.Branches.start_simple
#print axioms FHTransfer.Branches.side_value
#print axioms FHTransfer.Branches.side_peak
#print axioms FHTransfer.Branches.side_hi
#print axioms FHTransfer.Branches.side_cross
