import BranchLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Tower
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Bridge.Deform.PairsLift
variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem persist_in {f : E × V → V} {x : E} {p : V} {U : E × V → Prop}
    (hd : ContDiff ℝ 1 f) (hp : f (x,p)=0)
    (hs : ∀ u : V, HasDerivAt (fun t : ℝ => f (x,p+t • u)) 0 0 → u=0)
    (hU : ∀ᶠ z in 𝓝 (x,p), U z) :
    ∀ᶠ z : E in 𝓝 x, ∃ u, f (z,u)=0 ∧ U (z,u) := by
  have hc : ContDiff ℝ 1 (full f) := contDiff_fst.prodMk hd
  have hh := hc.hasStrictFDerivAt (x:=(x,p)) le_rfl
  have he := hh.map_nhds_eq_of_surj (full_range hs hh.hasFDerivAt)
  have hm : ∀ᶠ v in 𝓝 (full f (x,p)), ∃ y, full f y=v ∧ U y := by
    rw [←he,Filter.eventually_map]
    exact hU.mono (fun v hv => ⟨v,rfl,hv⟩)
  have ht : full f (x,p)=(x,0) := by simp [full,hp]
  rw [ht] at hm
  have hn : Continuous (fun t : E => (t,(0:V))) := by fun_prop
  filter_upwards [hn.continuousAt.eventually hm] with z hz
  obtain ⟨⟨a,u⟩,ha,hu⟩ := hz
  have hh' := Prod.mk.inj ha
  have h₁ : a=z := hh'.1
  subst a
  exact ⟨u,hh'.2,hu⟩

end FHTransfer.Tower
#print axioms FHTransfer.Tower.persist_in
