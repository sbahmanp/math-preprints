import SideRoots

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 5000000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


def multiplier (p : Point) := 1+Family.delta p*p 4+width p*p 5
def sideD (h r : ℝ) (p : Point) :=
  (1-r^2*h^2)*((1-h)*p 4+1)*(1+p 3*p 7)

def sideN (h r : ℝ) (p : Point) :=
  -(1+p 3*p 7)*((1-2*h^2)*p 0^2-h^2*p 1^2+2*(1-r^2*h^2)*h*p 4*p 2*h*p 6)+
  2*(1-r^2*h^2)*h*p 4*(p 2^2+p 3^2*h^2*p 6^2)

def diffD (p : Point) := multiplier p*factor p
def diffN (p : Point) (q v : ℝ) := (p 5+width p)*drift p q v

variable {p : Point} {h r : ℝ}

lemma increment (hu : UnitPairs p) :
    multiplier p*(Family.delta p-p 4)=(p 5+width p)*lo p := by
  have hw := unit_width hu
  unfold multiplier lo width Family.delta at *
  linear_combination - (p 1^2-p 0^2)*hu.a + p 4*hw

lemma divided_increment (he : system h r p=0) :
    diffD (rescale h r p)*(Family.delta (rescale h r p)-h*p 4)=
      r*diffN (rescale h r p) (p 2) (h*p 6) := by
  have hw := increment (circles he)
  have hv := divided (circles he) (show last _=0 from congrFun he 7)
    (show rescale h r p 2=r*p 2 from rfl)
    (show rescale h r p 6=r*(h*p 6) from mul_assoc _ _ _)
  change diffD (rescale h r p)*(Family.delta (rescale h r p)-rescale h r p 4)=_
  unfold diffD diffN
  linear_combination factor (rescale h r p)*hw + (rescale h r p 5+width (rescale h r p))*hv

lemma side_ri (he : system h r p=0) :
    sideD h r p*((1+h)*p 4-1)=r^2*sideN h r p := by
  have hw : (r*p 2)^2+p 3^2=1 := (circles he).w
  have ha : (h*p 4)^2+p 5^2=1 := (circles he).a
  have hc : (r*h*p 6)^2+p 7^2=1 := (circles he).c
  have hb : ri h r p=0 := congrFun he 5
  unfold ri at hb
  rw [hc] at hb
  unfold sideD sideN
  linear_combination (1+p 3*p 7)*hb+(1+p 3*p 7)*(1-r^2*h^2)*ha-
    2*(1-r^2*h^2)*h*p 4*(hw+p 3^2*hc)

def weight (h r : ℝ) (p : Point) := diffD (rescale h r p)*sideD h r p

def changeN (a : Side.Seed h) (r : ℝ) (p : Point) :=
  diffN (rescale h r p) (p 2) (h*p 6)*sideD h r p+
    r*h*a.u*sideN h r p*diffD (rescale h r p)

variable (a : Side.Seed h)

lemma exact_increment (he : system h r p=0) :
    weight h r p*(Family.delta (rescale h r p)-h*a.u)=r*changeN a r p := by
  have hc := side_ri he
  have ho : sideD h r p*(h*p 4-h*a.u)=r^2*h*a.u*sideN h r p := by
    linear_combination h*a.u*hc-h*sideD h r p*p 4*a.scale
  have hd := divided_increment he
  unfold weight changeN
  linear_combination sideD h r p*hd+diffD (rescale h r p)*ho

lemma weight_pos (hm : h≤2/5) (i : Bool) : 0<weight h 0 (start a i) := by
  have hx := a.xp
  have hy := a.yp
  have hu := a.up
  have hb := a.bp
  have hp : 0<1-h := by linarith
  rw [weight,side_value]
  cases i <;> simp [start,Outer.base,Side.Seed.start,diffD,multiplier,factor,sideD,center,
    width,Family.delta,side_delta,←sq] <;> positivity

lemma center_formula :
    multiplier (center a)=2 := by
  simp [multiplier,Family.delta,width,center,side_width,side_delta]
  linear_combination a.turn

def slope0 (a : Side.Seed h) (i : Bool) :=
  if i then 4*a.b*a.y*h*a.u else 2*a.b*a.y

lemma center_drift (q v : ℝ) :
    drift (center a) q v=4*a.y*a.b*(q+v-2*h*a.u*v) := by
  simp [drift,center]
  linear_combination 2*a.b*(q+v-2*h*a.u*v)*(a.y*a.scale-a.cross)

lemma center_change (i : Bool) : changeN a 0 (start a i)=weight h 0 (start a i)*slope0 a i := by
  unfold changeN weight diffD diffN
  rw [side_value,center_formula,center_drift]
  cases i <;> simp [width,factor,center,side_width,start,Outer.base,Side.Seed.start,slope0]
  · ring
  linear_combination -16*a.y*a.b^2*h*sideD h 0 ![a.x,a.y,h,1,a.u,a.b,1,1]*a.scale

end FHTransfer.Branches
#print axioms FHTransfer.Branches.increment
#print axioms FHTransfer.Branches.divided_increment
#print axioms FHTransfer.Branches.side_ri
#print axioms FHTransfer.Branches.exact_increment
#print axioms FHTransfer.Branches.weight_pos
#print axioms FHTransfer.Branches.center_formula
#print axioms FHTransfer.Branches.center_drift
#print axioms FHTransfer.Branches.center_change
