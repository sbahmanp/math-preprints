import JTest

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

open FHTransfer.Validation
open FHTransfer.Validation.Example

lemma inverse_bound {n : ℕ} (F : Fin n → Formula n) {M : ℤ} (hM : 0<M)
    (v : ∀ i, Valid M i (F i).jet)
    {x y : Vec n} (hx : ‖x‖≤1) (hy : ‖y‖≤1) (hz : ∀ i, (F i).eval y=0) :
    ‖x-y‖≤2*‖fun i => (F i).eval x / (M:ℝ)‖ := by
  let w : Vec n := fun i => (F i).eval x/(M:ℝ)
  have hp : (0:ℝ)<M := by exact_mod_cast hM
  have ht : ‖(x-y)-w‖≤1/2*‖x-y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤1/2*‖x-y‖)).mpr ?_
    intro i
    have hu := ((Bound.affine 0 (elementary M i)).sub (F i).bound).total hx hy
    have hi : |(M*x i-(F i).eval x)-(M*y i-(F i).eval y)|≤
        (Validation.residual M i (F i).jet:ℝ)*‖x-y‖ := by
      simpa [apply_element,Jet.sub,Jet.affine,Validation.residual] using hu
    have hj : 2*(Validation.residual M i (F i).jet:ℝ)≤M := by exact_mod_cast (v i).2
    have he : ((x-y)-w) i=((M*x i-(F i).eval x)-(M*y i-(F i).eval y))/(M:ℝ) := by
      simp only [w,Pi.sub_apply,hz]
      field_simp
      ring
    rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hj (norm_nonneg (x-y))]
  have hh := norm_add_le ((x-y)-w) w
  rw [sub_add_cancel] at hh
  change ‖x-y‖≤2*‖w‖
  linarith

def errorVector (x : Vec 8) : Vec 8 :=
  fun i => (test i).eval x / (Example.scale:ℝ)

theorem residual_error {x y : Vec 8} (hx : ‖x‖≤1) (hy : ‖y‖≤1)
    (he : polynomial (point y)=0) : ‖x-y‖≤2*‖errorVector x‖ := by
  apply inverse_bound test (show 0<Example.scale by decide +kernel) certificate hx hy
  intro i
  rw [homogeneity,he,Pi.zero_apply,mul_zero]

theorem unique_in_box : ∃! x : Vec 8, ‖x‖≤1 ∧ polynomial (point x)=0 := by
  obtain ⟨x,hx,he⟩ := in_box
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,hg⟩
  have hh : errorVector y=0 := by
    funext i
    simp [errorVector,homogeneity,hg]
  have hf := residual_error hy hx he
  rw [hh,norm_zero,mul_zero] at hf
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hf (norm_nonneg _)))

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.inverse_bound
#print axioms FHTransfer.Obstruction.residual_error
#print axioms FHTransfer.Obstruction.unique_in_box
