import Radial
import TopShape
import SideShape

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {w : Parameter} {p : Point}

lemma keep_passage {q v : Ambient 8 → ℝ} (hq : Continuous q) (hv : Continuous v)
    (f : Passage w p (q (w,p)) (v (w,p))) :
    ∀ᶠ z : Ambient 8 in 𝓝 (w,p), Passage z.1 z.2 (q z) (v z) := by
  have h1 : ∀ᶠ z : Ambient 8 in 𝓝 (w,p), Sector (physical z.1 z.2) :=
    physical_cont.continuousAt.eventually (keep_sector f.slope.toSector)
  have h2 : ∀ᶠ z : Ambient 8 in 𝓝 (w,p), radial_cross z.1 z.2 := by
    unfold radial_cross
    apply keep_cross
    all_goals first | exact f.cross | (apply Continuous.continuousAt; first | fun_prop | (simp [H,R]; fun_prop))
  have h3 : ∀ᶠ z : Ambient 8 in 𝓝 (w,p),
      0<z.2 1 ∧ 0<z.2 4 ∧ |R z.1*z.2 6|<4*z.2 0*z.2 1*z.2 4 ∧
      0<drift (physical z.1 z.2) (q z) (v z) := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      apply keep_lt
      · apply Continuous.continuousAt
        first | fun_prop | (simp only [R]; fun_prop)
      · apply Continuous.continuousAt
        first | fun_prop | (simp [drift,physical,rescale,H,R]; fun_prop)
      · first | exact f.slope.y | exact f.up | exact f.size | exact f.slope.forward
  have h4 : ∀ᶠ z : Ambient 8 in 𝓝 (w,p),
      q z≠0 ∧ (q z)^2≠(2*v z*z.2 7)^2 ∧
      drift (physical z.1 z.2) (q z) (v z)^2≠(factor (physical z.1 z.2)*v z)^2 := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_⟩
    all_goals
      apply keep_ne
      · apply Continuous.continuousAt
        first | fun_prop | (simp [drift,physical,rescale,H,R]; fun_prop)
      · apply Continuous.continuousAt
        first | fun_prop | (simp [factor,physical,rescale,H,R]; fun_prop)
      · first | exact f.slope.z | exact f.slope.twice | exact f.slope.clear
  filter_upwards [h1,h2,h3,h4] with z hs hx hl hn
  exact ⟨⟨hs,hl.1,hn.1,hn.2.1,hl.2.2.2,hn.2.2⟩,hl.2.1,hl.2.2.1,hx⟩

lemma top_patch (hh : H w=0) (hr : 0<R w) (hr' : R w≤1) :
    ∀ᶠ z in 𝓝 w, Solved z := by
  obtain ⟨b⟩ := Skew.seed (r:=R w) ⟨hr.le,hr'⟩
  apply simple_persist (w:=w) (p:=b.start)
  · change system (H w) (R w) b.start=0
    rw [hh]
    exact b.root
  · rw [hh]
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := Skew.reduce_deriv (R w) (p:=b.start) rfl rfl hu
    exact b.kernel h₁ h₂ h₃
  have hf : Free (physical w b.start) := by
    rw [physical,hh]
    exact Top.free b hr
  have he : ∀ᶠ z : Ambient 8 in 𝓝 (w,b.start), Free (physical z.1 z.2) :=
    physical_cont.continuousAt.eventually (keep_free hf)
  exact he.mono fun _ h _ _ _ => h

end FHTransfer.Family
#print axioms FHTransfer.Family.keep_passage
#print axioms FHTransfer.Family.top_patch
