import Patch

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 4200000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

namespace Inner

def den (w : Parameter) := 1-(R w*H w)^2
def outerG (w : Parameter) (p : Point) := (1-2*H w^2)*p 4^2-p 5^2
def outerL (w : Parameter) (p : Point) := (1-2*(R w*H w)^2)*p 6^2-p 7^2

def firstNum (w : Parameter) (p : Point) :=
  -(1-2*H w^2)*w.2*R w*p 0^2+w.2*R w*H w^2*p 1^2 -
    2*den w*(1-w.2)*p 4*(R w*p 2*((R w*H w)*p 6)+p 3*p 7)

def denom (w : Parameter) (p : Point) :=
  2*den w*p 4*(1-2*(R w*H w)^2)*p 6

def num (w : Parameter) (p : Point) :=
  -2*den w*p 0*w.2*p 2-firstNum w p*outerL w p -
    2*den w*(w.2*p 6*(1-2*H w^2)*p 0*p 4-w.2*H w*p 6*p 1*p 5)+
    2*den w*(1-w.2)*p 4*p 3*p 7

def auxV (w : Parameter) (p : Point) := denom w p*(1-w.2)*p 6

variable {w : Parameter} {p : Point}

lemma strip (he : equations (w,p)=0) : den w*outerG w p=w.1*firstNum w p := by
  have hs : system (H w) (R w) p=0 := he
  have h : ri (H w) (R w) p=0 := congrFun hs 5
  have hc : (R w*H w*p 6)^2+p 7^2=1 := (circles hs).c
  unfold ri at h
  rw [hc] at h
  unfold den outerG firstNum
  simp only [den,H,R] at h ⊢
  linear_combination h

/-- q/t is regular on the inner branch after eliminating the first quadratic term. -/
lemma eliminate (he : equations (w,p)=0) : denom w p*p 2=w.1*num w p := by
  have hs : system (H w) (R w) p=0 := he
  have h : rr (H w) (R w) p=0 := congrFun hs 6
  have h' := strip he
  unfold rr at h
  unfold outerG at h'
  unfold denom num outerL
  simp only [H,R] at h h' ⊢
  linear_combination den w*h-((1-2*(w.1*w.2*(w.1*(1-w.2)))^2)*p 6^2-p 7^2)*h'

lemma normalized (he : equations (w,p)=0) (hd : 0<denom w p) :
    R w*p 2=w.1*R w/denom w p*num w p ∧
    R w*H w*p 6=w.1*R w/denom w p*auxV w p := by
  have h := eliminate he
  constructor
  · field_simp
    linear_combination R w*h
  unfold auxV H
  field_simp

lemma num_cont : Continuous (fun z : Ambient 8 => num z.1 z.2) := by
  unfold num firstNum outerL den R H
  fun_prop

lemma denom_cont : Continuous (fun z : Ambient 8 => denom z.1 z.2) := by
  unfold denom den R H
  fun_prop

lemma aux_cont : Continuous (fun z : Ambient 8 => auxV z.1 z.2) := by
  unfold auxV denom den R H
  fun_prop

end Inner

end FHTransfer.Family
#print axioms FHTransfer.Family.Inner.strip
#print axioms FHTransfer.Family.Inner.eliminate
#print axioms FHTransfer.Family.Inner.normalized
#print axioms FHTransfer.Family.Inner.num_cont
#print axioms FHTransfer.Family.Inner.denom_cont
#print axioms FHTransfer.Family.Inner.aux_cont
