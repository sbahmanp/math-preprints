import SignedScale

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {h r m n : ℝ} {p : Point}

def Solution (m n : ℝ) (p : Point) := UnitPairs p ∧ balances m n p=0

lemma rescale_onto (hh : 0<h) (hr : 0<r) (x : Point) : ∃ p, rescale h r p=x := by
  refine ⟨![x 0,x 1,x 2/r,x 3,x 4/h,x 5,x 6/(r*h),x 7],?_⟩
  funext i
  fin_cases i <;> simp [rescale,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hh.ne',
    mul_div_cancel₀ _ (mul_pos hr hh).ne']

lemma physical_iff (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) :
    system h r p=0 ↔ Solution m n (rescale h r p) := by
  constructor
  · exact fun he => ⟨circles he,physical_balances hh hr hm hn he⟩
  rintro ⟨hu,hb⟩
  have h0 := balances_suffice hu hb
  have hx : p 0^2+p 1^2=1 := hu.x
  have hz : (r*p 2)^2+p 3^2=1 := hu.w
  have ha : (h*p 4)^2+p 5^2=1 := hu.a
  have hc : (r*h*p 6)^2+p 7^2=1 := hu.c
  unfold system
  rw [hx,hz,ha,hc,undo_ir hh hr hm hn,undo_ri hh hr hm hn,
    undo_rr hh hr hm hn,undo_pp hh hr hm hn,h0]
  funext i
  fin_cases i <;> simp [baseGrid]

lemma normal_iff (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) :
    Normal h r p ↔ Solution m n (rescale h r p) ∧ Standard (rescale h r p) :=
  and_congr (physical_iff hh hr hm hn) Iff.rfl

end FHTransfer.Branches
#print axioms FHTransfer.Branches.rescale_onto
#print axioms FHTransfer.Branches.physical_iff
#print axioms FHTransfer.Branches.normal_iff
