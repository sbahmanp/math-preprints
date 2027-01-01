import QZLeading

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew.Side

structure Seed (h : ℝ) where
  x : ℝ
  y : ℝ
  u : ℝ
  b : ℝ
  xp : 0<x
  yp : 0<y
  up : 0<u
  bp : 0<b
  scale : (1+h)*u=1
  unit : x^2+y^2=1
  turn : h^2*u^2+b^2=1
  cross : y*u=x*b

theorem seed {h : ℝ} (hh : 0≤h) : Nonempty (Seed h) := by
  let u := 1/(1+h)
  let q := Real.sqrt (1+2*h)
  let a := Real.sqrt (2+2*h)
  have hp : 0<u := by unfold u; positivity
  have hq : 0<q := by unfold q; positivity
  have ha : 0<a := by unfold a; positivity
  have he : (1+h)*u=1 := mul_one_div_cancel (by positivity)
  have hq' : q^2=1+2*h := Real.sq_sqrt (by positivity)
  have ha' : a^2=2+2*h := Real.sq_sqrt (by positivity)
  refine ⟨⟨1/a,q/a,u,q*u,by positivity,by positivity,hp,by positivity,he,?_,?_,?_⟩⟩
  · rw [div_pow,div_pow,ha',hq']
    field_simp
    ring
  · rw [mul_pow,hq']
    linear_combination ((1+h)*u+1)*he
  · ring

namespace Seed
variable {h : ℝ} (a : Seed h)

def start : Point := ![a.x,a.y,h,1,a.u,a.b,1,1]

lemma main : (1-2*h^2)*a.u^2-a.b^2+2*h*a.u=0 := by
  linear_combination ((1-h)*a.u+1)*a.scale-a.turn

lemma root : system h 0 a.start=0 := by
  rw [at_limit h (p:=a.start) rfl rfl]
  funext i
  fin_cases i <;> simp [lead,start,a.unit,a.turn,a.main] <;>
    first | ring1 | linear_combination a.cross-a.y*a.scale

end Seed
end Skew.Side

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Side.seed
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Side.Seed.main
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Side.Seed.root
