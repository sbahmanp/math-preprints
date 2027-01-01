import Outer

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 3600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew




/-- A continuous graph near a simple boundary root, including local
exhaustion of all zeros. -/
structure Chart (h : ℝ) (p : Point) (g : ℝ → Point) : Prop where
  origin : g 0=p
  cont : ContinuousAt g 0
  roots : ∀ᶠ r in 𝓝 (0:ℝ), system h r (g r)=0
  only : ∀ᶠ z : ℝ × Point in 𝓝 (0,p), system h z.1 z.2=0 → z.2=g z.1

theorem chart {h : ℝ} {p : Point} (hp : system h 0 p=0)
    (hs : ∀ u : Point, HasDerivAt (fun t => system h 0 (path p u t)) 0 0 → u=0) :
    ∃ g : ℝ → Point, Chart h p g := by
  let f : ℝ × Point → Point := fun z => system h z.1 z.2
  let x : ℝ × Point := (0,p)
  have hd : ContDiff ℝ 1 f := Skew.smooth.comp
    (show ContDiff ℝ 1 (fun z : ℝ × Point => ((h,z.1),z.2)) by fun_prop)
  have hc : ContDiff ℝ 1 (full f) := contDiff_fst.prodMk hd
  have hh := hc.hasStrictFDerivAt (x:=x) le_rfl
  let D := fderiv ℝ (full f) x
  have hv : LinearMap.range D=⊤ := full_range (f:=f) (x:=0) (p:=p) hs hh.hasFDerivAt
  have ht := LinearMap.range_eq_top.mp hv
  let E := (LinearEquiv.ofBijective (D : (ℝ × Point) →ₗ[ℝ] (ℝ × Point))
    ⟨LinearMap.injective_iff_surjective.mpr ht,ht⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (full f) (E : (ℝ × Point) →L[ℝ] (ℝ × Point)) x := hh
  let inv := he.localInverse (full f) E x
  let line : ℝ → ℝ × Point := fun r => (r,0)
  have hm : full f x=line 0 := by simpa [full,f,x,line] using hp
  have h0 : inv (line 0)=x := by rw [←hm]; exact he.localInverse_apply_image
  have h1 : ContinuousAt inv (line 0) := by rw [←hm];exact he.localInverse_continuousAt
  have hn : ContinuousAt line 0 := by unfold line; fun_prop
  refine ⟨fun r => (inv (line r)).2,congrArg Prod.snd h0,(h1.comp hn).snd,?_,?_⟩
  · have hu : ∀ᶠ y in 𝓝 (line 0), full f (inv y)=y := by rw [←hm];exact he.eventually_right_inverse
    filter_upwards [hn.eventually hu] with r hr
    have h2 : (inv (line r)).1=r := congrArg Prod.fst hr
    have h3 : system h (inv (line r)).1 (inv (line r)).2=0 := congrArg Prod.snd hr
    rwa [h2] at h3
  have hl : ∀ᶠ z in 𝓝 x, inv (full f z)=z := he.eventually_left_inverse
  filter_upwards [hl] with z hz heq
  have hm' : full f z=line z.1 := by simp [full,f,line,heq]
  rw [hm'] at hz
  exact congrArg Prod.snd hz.symm

end FHTransfer.Branches
#print axioms FHTransfer.Branches.chart
