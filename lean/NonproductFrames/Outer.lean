import QZSeed
import QSSmooth
import TPersist
import QSKernel
import QGeneral

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open Skew.Side
namespace Outer
variable {h : ℝ} (a : Skew.Side.Seed h)

/-- The axial solution not used in the original small-product argument. -/
def base : Point := ![a.x,a.y,1,1,a.u,a.b,0,1]

lemma root : system h 0 (base a)=0 := by
  rw [Side.at_limit h (p:=base a) rfl rfl]
  funext i
  fin_cases i <;> simp [Side.lead,base,a.unit,a.turn]
  all_goals first | ring1 | linear_combination a.main | linear_combination -a.main |
    linear_combination a.cross-a.y*a.scale

lemma simple (u : Point)
    (hd : HasDerivAt (fun t => system h 0 (path (base a) u t)) 0 0) : u=0 := by
  obtain ⟨e3,e7,hs⟩ := Side.reduce_deriv h (p:=base a) rfl rfl hd
  have h0 := congrFun hs 0
  have h2 := congrFun hs 2
  have h4 := congrFun hs 4
  have h5 := congrFun hs 5
  have h6 := congrFun hs 6
  have h7 := congrFun hs 7
  simp [Side.slope,base] at h0 h2 h4 h5 h6 h7
  have e4 : u 4=0 := by
    linear_combination (h2+h5)/2-(1-h)*u 4*a.scale
  have e5 : u 5=0 := by
    apply mul_left_cancel₀ a.bp.ne'
    linear_combination h2/2-h^2*a.u*e4
  have e6 : u 6=0 := by
    apply mul_left_cancel₀ a.up.ne'
    linear_combination (h6+h5)/2
  have e2 : u 2=0 := by linear_combination (h4+(1-h^2)*h2)/2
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

end Outer

end FHTransfer.Family
#print axioms FHTransfer.Family.Outer.root
#print axioms FHTransfer.Family.Outer.simple
