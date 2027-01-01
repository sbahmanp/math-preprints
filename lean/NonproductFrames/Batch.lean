import Separate

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 350000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


lemma many {J : Type} [Finite J] (f : J → ℝ → ℝ)
    (a : ∀ i j : J, i≠j → ∀ᶠ r in 𝓝 (0:ℝ), r≠0 → f i r≠f j r) :
    ∀ᶠ r in 𝓝 (0:ℝ), r≠0 → Function.Injective (fun j => f j r) := by
  have hx : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j : J, i≠j → r≠0 → f i r≠f j r := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ h' => False.elim (h' hij))
    exact (a i j hij).mono (fun _ hv _ => hv)
  filter_upwards [hx] with r hg hr
  intro i j he
  by_contra hy
  exact hg i j hy hr he

lemma upright_rescaled {h r : ℝ} {p : Point} (hf : Free (rescale h r p)) : Standard p := by
  have he := hf.toSector.toUpright
  exact ⟨he.x.le,he.t.le,he.b.le,he.d.le⟩

variable {h : ℝ} {d : Data h} {g : Graphs}

lemma Covers.batch (cg : Covers d g) (hh : Range h) :
    ∀ᶠ r in 𝓝 (0:ℝ), r≠0 →
    (∀ j, Normal h r (branch g j r) ∧ Free (point h g j r) ∧ Peak (point h g j r)) := by
  have ht := Filter.eventually_all.mpr (cg.regular hh)
  filter_upwards [ht] with r hr hr' j
  obtain ⟨a,b,c⟩ := hr j hr'
  exact ⟨⟨a,upright_rescaled (p:=branch g j r) (h:=h) (r:=r) b⟩,b,c⟩

theorem Covers.eight (cg : Covers d g) (hh : Range h) :
    ∀ᶠ r in 𝓝 (0:ℝ), r≠0 →
    (∀ j, Normal h r (branch g j r) ∧ Free (point h g j r) ∧ Peak (point h g j r)) ∧
    Function.Injective (fun j => Family.delta (point h g j r)^2) := by
  have hx := many (fun (j : Ind) r => Family.delta (point h g j r)^2)
    (fun i j hne => cg.separate hh (j:=i) (k:=j) hne)
  exact ((cg.batch hh).and hx).mono (fun _ hv hr => ⟨hv.1 hr,hv.2 hr⟩)

end FHTransfer.Branches
#print axioms FHTransfer.Branches.many
#print axioms FHTransfer.Branches.upright_rescaled
#print axioms FHTransfer.Branches.Covers.batch
#print axioms FHTransfer.Branches.Covers.eight
