import BranchLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

section
variable {E : Type} [TopologicalSpace E]

/-- One neighborhood of scale zero works over a compact parameter set. -/
lemma uniform {K : Set E} {P : ℝ × E → Prop} (hc : IsCompact K)
    (hp : ∀ x∈K, ∀ᶠ y in 𝓝 ((0:ℝ),x), P y) :
    ∃ ε>0, ∀ h : ℝ, |h|<ε → ∀ x∈K, P (h,x) := by
  let S := {v | P v}
  have hs : ∀ x ∈ K, S ∈ (𝓝 (0:ℝ)) ×ˢ (𝓝 x) := by
    intro x hx
    rw [←nhds_prod_eq]
    exact hp x hx
  obtain ⟨U,hu,V,hv,hw⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall hs)
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ε,he,?_⟩
  intro h hh x hx
  have hm : h∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq] using hh
  exact hw (show (h,x) ∈ U ×ˢ V from ⟨hb hm,subset_of_mem_nhdsSet hv hx⟩)

end

def height (m : ℕ) := (Real.sqrt (m:ℝ))⁻¹
def ratio (m n : ℕ) := Real.sqrt ((m:ℝ)/n)

lemma height_pos {m : ℕ} (hm : 0<m) : 0<height m := by unfold height; positivity

lemma height_sq {m : ℕ} (hm : 0<m) : (m:ℝ)*height m^2=1 := by
  rw [height,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀]
  positivity

lemma ratio_pos {m n : ℕ} (hm : 0<m) (hn : 0<n) : 0<ratio m n := by unfold ratio; positivity

lemma second_sq {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    (n:ℝ)*(ratio m n^2*height m^2)=1 := by
  rw [ratio,Real.sq_sqrt (by positivity),←mul_assoc,mul_div_cancel₀ _ (by positivity),height_sq hm]

theorem small_height {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ m : ℕ, N<m → |height m|<ε := by
  obtain ⟨N,hn⟩ := exists_nat_gt ((ε⁻¹)^2)
  refine ⟨N,?_⟩
  intro m hm
  have hp : 0<m := Nat.zero_lt_of_lt hm
  have hq : ε⁻¹<Real.sqrt (m:ℝ) := by
    have hh := hn.trans (show (N:ℝ)<m by exact_mod_cast hm)
    rw [←Real.sqrt_sq (inv_pos.mpr he).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hh
  rw [abs_of_pos (height_pos hp),height]
  exact (inv_lt_comm₀ (by positivity) he).mpr hq

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.uniform
#print axioms FHTransfer.Bridge.Deform.PairsLift.small_height
