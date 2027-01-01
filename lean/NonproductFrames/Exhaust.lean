import Bound

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 500000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {h : ℝ} {d : Data h} {g : Graphs}

lemma closed_normal (h : ℝ) : IsClosed {z : Stage | Normal h z.1 z.2} := by
  have hd : ContDiff ℝ 1 (fun z : Stage => system h z.1 z.2) := Skew.smooth.comp
    (show ContDiff ℝ 1 (fun z : Stage => ((h,z.1),z.2)) by fun_prop)
  have hc (i : Fin 8) : IsClosed {z : Stage | 0≤z.2 i} :=
    isClosed_le continuous_const (by fun_prop)
  exact (isClosed_eq hd.continuous continuous_const).inter
    ((hc 0).inter ((hc 3).inter ((hc 5).inter (hc 7))))

def Captured (h : ℝ) (g : Graphs) (z : Stage) :=
  Normal h z.1 z.2 → ∃ j, z.2=branch g j z.1

lemma Covers.locally (cg : Covers d g) (p : Point) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), Captured h g z := by
  by_cases hp : Normal h 0 p
  · obtain ⟨s,e,i,he⟩ := centers d hp
    have hc : Continuous (fun z : Stage => (neg e z.1,adjust s e z.2)) :=
      ((neg_cont e).comp continuous_fst).prodMk ((adjust_cont s e).comp continuous_snd)
    have ht := hc.tendsto (0,p)
    simp only [neg0,he] at ht
    filter_upwards [ht.eventually (cg s i).only] with z hz
    intro hn
    refine ⟨(s,e,i),?_⟩
    have hj : adjust s e z.2=g s i (neg e z.1) := hz (normalized hn s e).1
    simp only [branch,←hj,adjust_twice]
  have ht : ∀ᶠ z in 𝓝 ((0:ℝ),p), ¬Normal h z.1 z.2 :=
    (closed_normal h).isOpen_compl.mem_nhds hp
  exact ht.mono (fun _ hz hn => (hz hn).elim)

theorem Covers.exhaust (cg : Covers d g) (hh : Range h) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ p, Normal h r p → ∃ j, p=branch g j r := by
  have hc : IsCompact (closedBox h) := isCompact_Icc
  obtain ⟨ε,he,hu⟩ := PairsLift.uniform (P:=Captured h g) hc (fun p _ => cg.locally p)
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), |r|<min ε 1 :=
    (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)|<min ε 1))
  filter_upwards [ht] with r hr p hp
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hr
  exact hu r ha p (closed_bound hh hb hp) hp

end FHTransfer.Branches
#print axioms FHTransfer.Branches.closed_normal
#print axioms FHTransfer.Branches.Covers.locally
#print axioms FHTransfer.Branches.Covers.exhaust
