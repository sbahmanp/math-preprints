import SignedScale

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


variable {h : ℝ} {d : Data h} {g : Graphs}

lemma approach (e : Bool) : Tendsto (neg e) (𝓝 (0:ℝ)) (𝓝 0) := by
  simpa only [neg0] using (neg_cont e).tendsto 0

def baseValue (d : Data h) (s : Bool) := neg s h*(d s).u

def speed (d : Data h) (g : Graphs) (j : Ind) (r : ℝ) :=
  let z := neg j.2.1 r
  let p := g j.1 j.2.2 z
  neg j.2.1 (changeN (d j.1) z p/weight (neg j.1 h) z p)

lemma Covers.initial (cg : Covers d g) (s e i : Bool) :
    Family.delta (point h g (s,e,i) 0)=baseValue d s := by
  rw [representation,neg0,(cg s i).origin,side_value]
  simp [Family.delta,baseValue,center,side_delta]

lemma Covers.approach_chart (cg : Covers d g) (s e i : Bool) :
    Tendsto (fun r => (neg e r,g s i (neg e r))) (𝓝 0) (𝓝 (0,start (d s) i)) := by
  have hs := (cg s i).cont.tendsto
  rw [(cg s i).origin] at hs
  exact (approach e).prodMk_nhds (hs.comp (approach e))

lemma Covers.speed_origin (cg : Covers d g) (hh : Range h) (s e i : Bool) :
    speed d g (s,e,i) 0=neg e (slope0 (d s) i) := by
  have hp := weight_pos (d s) (hh.valid s).2.2 i
  simp only [speed,neg0,(cg s i).origin,center_change]
  rw [mul_div_cancel_left₀ _ hp.ne']

lemma Covers.speed_cont (cg : Covers d g) (hh : Range h) (s e i : Bool) :
    ContinuousAt (speed d g (s,e,i)) 0 := by
  have ht := cg.approach_chart s e i
  have hc := (cont_change (d s)).continuousAt.tendsto.comp ht
  have hw := (cont_weight (h:=neg s h)).continuousAt.tendsto.comp ht
  have hh' := hc.div hw (weight_pos (d s) (hh.valid s).2.2 i).ne'
  change Tendsto _ _ (𝓝 (speed d g (s,e,i) 0))
  simp only [speed,neg0,(cg s i).origin]
  exact ((neg_cont e).tendsto _).comp hh'

lemma Covers.value_cont (cg : Covers d g) (s e i : Bool) :
    ContinuousAt (fun r => Family.delta (point h g (s,e,i) r)) 0 := by
  have hc : Continuous (fun z : Stage => Family.delta (rescale (neg s h) z.1 z.2)) := by
    simp [Family.delta,rescale]; fun_prop
  have ht := hc.continuousAt.tendsto.comp (cg.approach_chart s e i)
  change Tendsto _ _ (𝓝 (Family.delta (point h g (s,e,i) 0)))
  simp only [representation,neg0,(cg s i).origin]
  exact ht

lemma Covers.local_data (cg : Covers d g) (hh : Range h) (s e i : Bool) :
    ∀ᶠ r in 𝓝 (0:ℝ),
      system (neg s h) (neg e r) (g s i (neg e r))=0 ∧
      Tests (neg s h) (neg e r) (g s i (neg e r)) ∧
      0<weight (neg s h) (neg e r) (g s i (neg e r)) := by
  have ha := cg.approach_chart s e i
  have hw := (cont_weight (h:=neg s h)).continuousAt (x:=((0:ℝ),start (d s) i))
  have hx := keep_lt continuousAt_const hw (weight_pos (d s) (hh.valid s).2.2 i)
  obtain ⟨a,b,c⟩ := hh.valid s
  exact ((approach e).eventually (cg s i).roots).and
    ((ha.eventually (keep_tests (starts_clear (d s) a b c i))).and (ha.eventually hx))

lemma Covers.increment (cg : Covers d g) (hh : Range h) (s e i : Bool) :
    ∀ᶠ r in 𝓝 (0:ℝ),
    Family.delta (point h g (s,e,i) r)-baseValue d s=r*speed d g (s,e,i) r := by
  filter_upwards [cg.local_data hh s e i] with r hr
  have hx := exact_increment (d s) hr.1
  rw [representation]
  simp only [speed,baseValue]
  rw [←neg_mul,←mul_div_assoc,eq_div_iff hr.2.2.ne',mul_comm]
  exact hx

theorem Covers.regular (cg : Covers d g) (hh : Range h) (j : Ind) :
    ∀ᶠ r in 𝓝 (0:ℝ), r≠0 → system h r (branch g j r)=0 ∧
      Free (point h g j r) ∧ Peak (point h g j r) := by
  rcases j with ⟨s,e,i⟩
  filter_upwards [cg.local_data hh s e i] with r hr hr'
  rw [representation]
  refine ⟨?_,hr.2.1.free hr.1 (neg_ne _ hr'),hr.2.1.1⟩
  simp only [branch,adjust_system,hr.1]

end FHTransfer.Branches
#print axioms FHTransfer.Branches.approach
#print axioms FHTransfer.Branches.Covers.initial
#print axioms FHTransfer.Branches.Covers.approach_chart
#print axioms FHTransfer.Branches.Covers.speed_origin
#print axioms FHTransfer.Branches.Covers.speed_cont
#print axioms FHTransfer.Branches.Covers.value_cont
#print axioms FHTransfer.Branches.Covers.local_data
#print axioms FHTransfer.Branches.Covers.increment
#print axioms FHTransfer.Branches.Covers.regular
