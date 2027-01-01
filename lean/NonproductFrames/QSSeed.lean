import QSShape
import QSLeading

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

structure Seed (r : ℝ) where
  x : ℝ
  y : ℝ
  j : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  low : 0≤r
  high : r≤1
  xp : 0<x
  yp : 0<y
  jp : 0≤j
  jl : j<1
  tp : 0<t
  up : 0<u
  vp : 0<v
  xunit : x^2+y^2=1
  wunit : r^2*j^2+t^2=1
  uunit : r^2*x^2+u^2=1
  vunit : j^2+v^2=1
  cross : x-r*j=y*t
  main : r*x-j+u*v=1

theorem seed {r : ℝ} (hr : r∈Set.Icc (0:ℝ) 1) : Nonempty (Seed r) := by
  obtain ⟨x,⟨hp,hl⟩,he⟩ := interior hr
  let j := shift (r*x)
  obtain ⟨hj,hq,hg⟩ := geometry (factor_bound hr ⟨hp.le,hl.le⟩)
  have hx : r*x<1 := (mul_le_of_le_one_left hp.le hr.2).trans_lt hl
  have hw : r*j<1 := (mul_le_of_le_one_left hj hr.2).trans_lt hq
  have hy' : 0<1-x^2 := by nlinarith
  have ht' : 0<1-(r*j)^2 := by nlinarith [mul_nonneg hr.1 (show 0≤j from hj)]
  have hu' : 0<1-(r*x)^2 := by nlinarith [mul_nonneg hr.1 hp.le]
  have hv' : 0<1-j^2 := by change 0<1-shift (r*x)^2; nlinarith
  let y := Real.sqrt (1-x^2)
  let t := Real.sqrt (1-(r*j)^2)
  let u := Real.sqrt (1-(r*x)^2)
  let v := Real.sqrt (1-j^2)
  have hy : y^2=1-x^2 := Real.sq_sqrt hy'.le
  have ht : t^2=1-(r*j)^2 := Real.sq_sqrt ht'.le
  have hu : u^2=1-(r*x)^2 := Real.sq_sqrt hu'.le
  have hv : v^2=1-j^2 := Real.sq_sqrt hv'.le
  have hup : 0<u := Real.sqrt_pos.mpr hu'
  have hvp : 0<v := Real.sqrt_pos.mpr hv'
  refine ⟨⟨x,y,j,t,u,v,hr.1,hr.2,hp,Real.sqrt_pos.mpr hy',hj,hq,Real.sqrt_pos.mpr ht',
    hup,hvp,by linear_combination hy,by linear_combination ht,
    by linear_combination hu,by linear_combination hv,sub_eq_zero.mp he,?_⟩⟩
  have hh : (u*v)^2=(1-r*x+j)^2 := by rw [mul_pow,hu,hv]; exact hg
  have hn : 0<1-r*x+j := add_pos_of_pos_of_nonneg (sub_pos.mpr hx) hj
  nlinarith only [hh,mul_pos hup hvp,hn]

namespace Seed
variable {r : ℝ} (b : Seed r)

def start : Point := ![b.x,b.y,-b.j,b.t,b.u,1,b.v,1]

lemma root : system 0 r b.start=0 := by
  rw [at_limit r (p:=b.start) rfl rfl]
  funext i
  fin_cases i <;> simp [lead,start,b.xunit,b.wunit,b.uunit,b.vunit,
    show r*b.x+ -b.j+b.u*b.v=1 from b.main]
  nlinarith only [b.cross]

end Seed
end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.seed
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Seed.root
