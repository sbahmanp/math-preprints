import Patch

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

namespace Outer

variable {w : Parameter} (a : Skew.Side.Seed (H w))

lemma ordinary (hw : w.2≤1) (hr : R w=0) (h1 : w.2≠1/2) (h2 : w.2≠2/3) :
    radial_cross w (base a) := by
  have hb := a.bp.ne'
  have hu := a.up.ne'
  have x : w.2^2≠((1-w.2)*a.u)^2 ∧ w.2^2≠(2*((1-w.2)*a.u)*a.b)^2 := by
    rcases mul_eq_zero.mp (show w.1*w.2=0 from hr) with h|h
    · have hz : H w=0 := by simp [H,h]
      have ha : a.u=1 := by simpa [hz] using a.scale
      have hh : a.b=1 := by
        have ht := a.turn
        simp [hz] at ht
        exact ht.resolve_right (by linarith only [a.bp])
      rw [ha,hh]
      constructor
      · intro e
        apply h1
        linarith
      intro e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · apply h2
        linarith
      · linarith
    · simp [h,eq_comm (a:=(0:ℝ)),hb,hu]
  unfold radial_cross
  constructor <;> simp [base,hr] <;> first | exact x.1 | exact x.2

lemma passage (hw : w.2≤1) (hl : 0≤H w) (hh : H w≤2/5 ∨ H w∈Set.Icc (1/2:ℝ) (3/5)) (hr : R w=0)
    (h1 : w.2≠1/2) (h2 : w.2≠2/3) :
    Passage w (base a) (base a 2) (H w*base a 6) := by
  have hx := a.xp
  have hy := a.yp
  have hu := a.up
  have hb := a.bp
  have hs : Sector (physical w (base a)) := by
    rw [physical,hr]
    exact sector a hl hh
  have he : 0<drift (physical w (base a)) (base a 2) (H w*base a 6) := by
    simp [drift,physical,rescale,base,hr]
    positivity
  refine ⟨⟨hs,a.yp,?_,?_,he,?_⟩,a.up,?_,ordinary a hw hr h1 h2⟩
  · simp [base]
  · simp [base]
  · rw [show H w*base a 6=0 by simp [base],mul_zero,zero_pow (by decide)]
    rw [show H w*base a 6=0 by simp [base]] at he
    exact pow_ne_zero _ he.ne'
  simp [base]
  positivity

lemma patch (hw : w.2≤1) (hl : 0≤H w) (hh : H w≤2/5 ∨ H w∈Set.Icc (1/2:ℝ) (3/5)) (hr : R w=0)
    (h1 : w.2≠1/2) (h2 : w.2≠2/3) :
    ∀ᶠ z in 𝓝 w, Solved z := by
  obtain ⟨b⟩ := Side.seed hl
  apply simple_persist (w:=w) (p:=base b)
  · change system (H w) (R w) (base b)=0
    rw [hr]
    exact root b
  · rw [hr]
    exact simple b
  have hg := keep_passage (q:=fun z => z.2 2) (v:=fun z => H z.1*z.2 6)
    (by fun_prop) (by unfold H; fun_prop) (passage b hw hl hh hr h1 h2)
  filter_upwards [hg] with z hz h0 r0 hs
  exact from_passage hz h0 r0 hs r0 rfl (by ring)

end Outer

end FHTransfer.Family
#print axioms FHTransfer.Family.Outer.ordinary
#print axioms FHTransfer.Family.Outer.passage
#print axioms FHTransfer.Family.Outer.patch
