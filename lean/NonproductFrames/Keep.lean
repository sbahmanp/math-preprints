import Barriers
import Outer

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {Z : Type} [TopologicalSpace Z] {x : Z}

lemma keep_lt {f g : Z → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : f x<g x) : ∀ᶠ z in 𝓝 x, f z<g z := hf.eventually_lt hg h

lemma keep_ne {f g : Z → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : f x≠g x) : ∀ᶠ z in 𝓝 x, f z≠g z := by
  have hh : ∀ᶠ z in 𝓝 x, f z-g z≠0 := (hf.sub hg).eventually_ne (sub_ne_zero.mpr h)
  exact hh.mono (fun _ hz => sub_ne_zero.mp hz)

lemma keep_sector {p : Point} (s : Sector p) : ∀ᶠ q in 𝓝 p, Sector q := by
  have hh : ∀ᶠ q in 𝓝 p, 0<q 0 ∧ 0<q 3 ∧ 0<q 5 ∧ 0<q 7 ∧ π/6<theta q ∧
      theta q+2*|beta q|+|alpha q|+2*|gamma q|<π/2 ∧
      |beta q|+|alpha q|+|gamma q|<π/6 := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply keep_lt
      · apply Continuous.continuousAt
        first | fun_prop | (simp only [theta,beta,alpha,gamma]; fun_prop)
      · apply Continuous.continuousAt
        first | fun_prop | (unfold theta; fun_prop)
      · first | exact s.x | exact s.t | exact s.b | exact s.d |
          exact s.window.low | exact s.window.high | exact s.window.span
  have gap : ∀ᶠ q in 𝓝 p, theta q+2*(|alpha q|+|gamma q|)<π/2 ∨
      π/2<theta q+2*(alpha q-|gamma q|) := by
    rcases s.window.gap with h|h
    · have hg : ∀ᶠ q in 𝓝 p, theta q+2*(|alpha q|+|gamma q|)<π/2 := by
        refine keep_lt ?_ continuousAt_const h
        apply Continuous.continuousAt; simp only [theta,alpha,gamma]; fun_prop
      exact hg.mono (fun _ g => Or.inl g)
    have hg : ∀ᶠ q in 𝓝 p, π/2<theta q+2*(alpha q-|gamma q|) := by
      refine keep_lt continuousAt_const ?_ h
      apply Continuous.continuousAt; simp only [theta,alpha,gamma]; fun_prop
    exact hg.mono (fun _ g => Or.inr g)
  filter_upwards [hh,gap] with q h g
  obtain ⟨x1,x2,x3,x4,l,b,r⟩ := h
  exact ⟨⟨x1,x2,x3,x4⟩,⟨l,b,r,g⟩⟩

lemma keep_cross {z a b c d e : Z → ℝ} (hz : ContinuousAt z x) (ha : ContinuousAt a x)
    (hb : ContinuousAt b x) (hc : ContinuousAt c x) (hd : ContinuousAt d x) (he : ContinuousAt e x)
    (s : Cross (z x) (a x) (b x) (c x) (d x) (e x)) :
    ∀ᶠ q in 𝓝 x, Cross (z q) (a q) (b q) (c q) (d q) (e q) := by
  have hh : ∀ᶠ q in 𝓝 x, (z q)^2≠(a q*d q+b q*c q)^2 ∧
      (z q)^2≠(a q*d q-b q*c q)^2 ∧ (z q)^2≠(2*a q*b q)^2 ∧
      (z q)^2≠(2*(a q*d q+b q*c q)*(b q*d q-e q))^2 ∧
      (z q)^2≠(2*(a q*d q-b q*c q)*(b q*d q+e q))^2 := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      apply keep_ne
      · fun_prop
      · fun_prop
      · first | exact s.left | exact s.right | exact s.middle | exact s.twiceL | exact s.twiceR
  filter_upwards [hh] with q h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

lemma keep_free {p : Point} (s : Free p) : ∀ᶠ q in 𝓝 p, Free q := by
  have hh : ∀ᶠ q in 𝓝 p, delta q≠0 ∧ lo q^2≠q 6^2 ∧ hi q^2≠q 6^2 ∧ q 2≠0 ∧
      q 2^2≠(2*q 6*q 7)^2 := by
    simp only [Filter.eventually_and]
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      apply keep_ne
      · apply Continuous.continuousAt
        first | fun_prop | (unfold delta; fun_prop) | (simp only [lo,hi,delta]; fun_prop)
      · apply Continuous.continuousAt; fun_prop
      · first | exact s.diag | exact s.low | exact s.high | exact s.axial | exact s.twice
  have ht : ∀ᶠ q in 𝓝 p, Cross (q 2) (q 4) (q 5) (q 6) (q 7) (q 4*q 6) := by
    apply keep_cross <;> first | exact s.cross | (apply Continuous.continuousAt; fun_prop)
  filter_upwards [hh,ht,keep_sector s.toSector] with q h a k
  exact ⟨k,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,a⟩

lemma rescale_cont {h r : Z → ℝ} {p : Z → Point} (hh : ContinuousAt h x)
    (hr : ContinuousAt r x) (hp : ContinuousAt p x) :
    ContinuousAt (fun z => rescale (h z) (r z) (p z)) x := by
  apply continuousAt_pi.mpr
  intro i
  have h (k : Fin 8) := continuousAt_pi.mp hp k
  fin_cases i <;> simp [rescale]
  · exact h 0
  · exact h 1
  · exact hr.mul (h 2)
  · exact h 3
  · exact hh.mul (h 4)
  · exact h 5
  · exact (hr.mul hh).mul (h 6)
  exact h 7

end FHTransfer.Family
#print axioms FHTransfer.Family.keep_sector
#print axioms FHTransfer.Family.keep_cross
#print axioms FHTransfer.Family.keep_free
#print axioms FHTransfer.Family.rescale_cont
