import PairGauge

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T]
variable {X : Matrix T T ℂ} {u : T → ℂ} {w : ℕ}

def energy (u : T → ℂ) : ℝ := ∑ i, ‖u i‖^2

omit [DecidableEq T] in
lemma energy_star (u : T → ℂ) : (energy u : ℂ)=star u ⬝ᵥ u := by
  unfold energy dotProduct
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj',Complex.ofReal_pow]

omit [DecidableEq T] in
lemma energy_pos {i : T} (h : u i≠0) : 0<energy u := by
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)⟩

lemma energy_mulVec (h : Xᴴ*X=(w:ℂ) • (1:Matrix T T ℂ)) (u : T → ℂ) :
    energy (X *ᵥ u)=w*energy u := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,energy_star,energy_star,star_mulVec,
    dotProduct_mulVec,vecMul_vecMul,h,vecMul_smul,vecMul_one,smul_dotProduct,smul_eq_mul]

omit [DecidableEq T] in
lemma energy_on {s : Finset T} (h : ∀ i, i∉s → u i=0) :
    energy u=∑ i ∈ s, ‖u i‖^2 := by
  symm
  exact Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [h i hi])

omit [DecidableEq T] in
lemma row_cauchy {s : Finset T} (h : ∀ i, i∉s → u i=0) (x : T → ℂ) :
    ‖x ⬝ᵥ u‖^2≤(∑ j ∈ s, ‖x j‖^2)*energy u := by
  have hv : x ⬝ᵥ u=∑ j ∈ s, x j*u j :=
    (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [h j hj])).symm
  rw [hv,energy_on h]
  apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖x j‖) (fun j => ‖u j‖))
  have ht := norm_sum_le s (fun j => x j*u j)
  simp only [norm_mul] at ht
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

/-- The actual squared mass inside the support rectangle, with any
forbidden entries contributing zero. -/
theorem rectangle_energy (h : Xᴴ*X=(w:ℂ) • (1:Matrix T T ℂ))
    {R B : Finset T} (hr : ∀ i, i∉R → (X *ᵥ u) i=0)
    (hb : ∀ i, i∉B → u i=0) (hu : 0<energy u) :
    (w:ℝ)≤∑ i ∈ R, ∑ j ∈ B, ‖X i j‖^2 := by
  apply le_of_mul_le_mul_right _ hu
  rw [←energy_mulVec h,energy_on hr,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => row_cauchy hb (X i)

end FHTransfer.Trades
#print axioms FHTransfer.Trades.energy_star
#print axioms FHTransfer.Trades.energy_pos
#print axioms FHTransfer.Trades.energy_mulVec
#print axioms FHTransfer.Trades.energy_on
#print axioms FHTransfer.Trades.row_cauchy
#print axioms FHTransfer.Trades.rectangle_energy
