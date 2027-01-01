import SideTests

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


variable {h r : ℝ} {p : Point} (a : Side.Seed h)

lemma keep_peak (hp : Peak p) : ∀ᶠ z in 𝓝 p, Peak z := by
  have ht : ∀ᶠ z in 𝓝 p, 0<Family.delta z^2 ∧ 0<width z ∧ |2*z 2*z 3|<width z ∧
      |2*(z 4*z 6-z 5*z 7)*(z 4*z 7+z 5*z 6)|<width z ∧
      |2*(z 4*z 6+z 5*z 7)*(z 4*z 7-z 5*z 6)|<width z := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      apply keep_lt
      · apply Continuous.continuousAt; fun_prop
      · apply Continuous.continuousAt; first | (unfold width;fun_prop) | (unfold Family.delta;fun_prop)
      · first | exact hp.pos | exact hp.wide | exact hp.second | exact hp.bulk | exact hp.other
  exact ht.mono (fun _ x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩)

abbrev Stage := ℝ × Point

lemma keep_tests (ht : Tests h r p) : ∀ᶠ z : Stage in 𝓝 (r,p), Tests h z.1 z.2 := by
  obtain ⟨hp,hs,hh,hc,hz,hq,hd⟩ := ht
  have f : ContinuousAt (fun z : Stage => rescale h z.1 z.2) (r,p) :=
    rescale_cont continuousAt_const continuousAt_fst continuousAt_snd
  have h0 := f.eventually (keep_peak hp)
  have h1 := f.eventually (keep_sector hs)
  have h2 : ∀ᶠ z : Stage in 𝓝 (r,p), hi (rescale h z.1 z.2)^2≠(rescale h z.1 z.2 6)^2 := by
    refine f.eventually (show ∀ᶠ w in 𝓝 (rescale h r p), hi w^2≠w 6^2 from ?_)
    apply keep_ne
    · unfold hi Family.delta;fun_prop
    · apply Continuous.continuousAt;fun_prop
    · exact hh
  have h3 : ∀ᶠ z : Stage in 𝓝 (r,p), let w := rescale h z.1 z.2
      Cross (w 2) (w 4) (w 5) (w 6) (w 7) (w 4*w 6) := by
    refine f.eventually (show ∀ᶠ w in 𝓝 (rescale h r p), Cross (w 2) (w 4) (w 5) (w 6) (w 7) (w 4*w 6) from ?_)
    apply keep_cross <;> first | exact hc | (apply Continuous.continuousAt;fun_prop)
  have h4 : ∀ᶠ z : Stage in 𝓝 (r,p), z.2 2≠0 ∧ z.2 2^2≠(2*(h*z.2 6)*z.2 7)^2 ∧
      drift (rescale h z.1 z.2) (z.2 2) (h*z.2 6)^2≠(factor (rescale h z.1 z.2)*(h*z.2 6))^2 := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_⟩
    all_goals
      apply keep_ne
      · apply Continuous.continuousAt
        first | fun_prop | (simp [drift,rescale];fun_prop)
      · apply Continuous.continuousAt
        first | fun_prop | (simp [factor,rescale];fun_prop)
      · first | exact hz | exact hq | exact hd
  filter_upwards [h0,h1,h2,h3,h4] with z t0 t1 t2 t3 t4
  exact ⟨t0,t1,t2,t3,t4⟩

lemma cont_weight : Continuous (fun z : Stage => weight h z.1 z.2) := by
  simp [weight,diffD,multiplier,width,Family.delta,factor,rescale,sideD];fun_prop

lemma cont_change : Continuous (fun z : Stage => changeN a z.1 z.2) := by
  simp [changeN,diffN,drift,sideN,diffD,multiplier,width,Family.delta,factor,rescale,sideD]
  fun_prop

end FHTransfer.Branches
#print axioms FHTransfer.Branches.keep_peak
#print axioms FHTransfer.Branches.keep_tests
#print axioms FHTransfer.Branches.cont_weight
#print axioms FHTransfer.Branches.cont_change
