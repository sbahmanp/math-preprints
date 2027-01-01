import HD001.Selection
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Convert a Laplace-transform bound with a multiplicative constant
to a square-exponential bound by one scalar Gaussian integral. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal

namespace HD001
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem gaussian_square_quarter :
    Bound (gaussianReal 0 1) (fun z => Real.exp ((z/2)^2)) 2 := by
  have he (z : ℝ) : Real.exp ((z/2)^2) * gaussianPDFReal 0 1 z =
      √2 * gaussianPDFReal 0 2 z := by
    simp only [gaussianPDFReal, NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
    rw [mul_left_comm, ← Real.exp_add, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    rw [show (z / 2)^2 + -z^2 / 2 = -z^2 / (2*2) by ring]
    field_simp
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF]
    exact ((integrable_gaussianPDFReal 0 2).const_mul √2).congr
      (ae_of_all _ fun z => (he z).symm)
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    simp_rw [mul_comm (gaussianPDFReal 0 1 _), he]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    norm_num [Real.sqrt_le_iff]

theorem Bound.laplaceToSquare [IsProbabilityMeasure μ] {X : Ω → ℝ} {M : ℝ}
    (hX : Measurable X) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, Bound μ (fun ω => Real.exp (t * X ω - t^2)) M) :
    Bound μ (fun ω => Real.exp ((X ω)^2 / 8)) (M * 2) := by
  let F : ℝ × Ω → ℝ := fun p => Real.exp (p.1 / 2 * X p.2)
  have hFm : Measurable F := by unfold F; fun_prop
  have hFg (z : ℝ) : Bound μ (fun ω => F (z,ω)) (M * Real.exp ((z/2)^2)) := by
    rw [mul_comm M]
    refine ((h (z/2)).mul (Real.exp_pos _).le).subfn
      (by unfold F; fun_prop) (fun _ => (Real.exp_pos _).le) ?_
    intro ω
    dsimp [F]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp := Bound.prod hFm (fun _ => (Real.exp_pos _).le)
    (gaussian_square_quarter.mul hM) hFg
  have hc (ω : Ω) : (∫ z, F (z,ω) ∂gaussianReal 0 1) = Real.exp ((X ω)^2 / 8) := by
    calc
      _ = mgf (fun z : ℝ => z) (gaussianReal 0 1) (X ω / 2) := by
        unfold mgf
        apply integral_congr_ae
        filter_upwards with z
        dsimp [F]
        congr 1
        ring
      _ = _ := by
        rw [mgf_fun_id_gaussianReal]
        simp only [NNReal.coe_one]
        congr 1
        ring
  have hi := hp.integ.integral_prod_right
  have hv := hp.le
  rw [integral_prod_symm _ hp.integ] at hv
  simp_rw [hc] at hi hv
  exact ⟨hi, hv⟩

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X : Ω → H} {D : ℝ}

namespace Weak

theorem of_laplace [IsProbabilityMeasure μ] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (hm : Measurable X) (hD : 0 < D)
    (h : ∀ v : H, ‖v‖ = 1 → ∀ t : ℝ, Bound μ
      (fun ω => Real.exp (t * (⟪X ω,v⟫/D) - t^2)) 6) :
    Weak μ X (3*D) := by
  intro v hv
  have hb := Bound.laplaceToSquare (X := fun ω => ⟪X ω,v⟫/D)
    (by fun_prop) (by norm_num : (0:ℝ) ≤ 6) (h v hv)
  let b : Budget μ :=
    ⟨_, fun ω => Real.one_le_exp_iff.mpr (by positivity), by fun_prop, hb.mono (by norm_num)⟩
  refine ⟨b, fun ω => ?_⟩
  have he : b.cost ω ^ 2 = (⟪X ω,v⟫/D)^2/8 := by
    rw [b.cost_sq]
    exact Real.log_exp _
  have hi : |⟪X ω,v⟫/D| ≤ 3 * b.cost ω := by
    nlinarith [sq_abs (⟪X ω,v⟫/D), b.nonneg ω, sq_nonneg (b.cost ω)]
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD] at hi
  linarith

end Weak

variable [IsProbabilityMeasure μ] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Z : Ω → H} {M : ℝ}

/-- Large fixed prefactor removed at the cost of a Euclidean displacement.
B is a measurable function of the observed Z, even on the original sample
space. There is no direction-radius hypothesis. -/
theorem repair_offset (hZ : Measurable Z) (hM : 1 ≤ M) (h : Offset μ Z M) :
    ∃ B : Ω → H, Measurable B ∧
      Bound μ (fun ω => Real.exp (‖B ω‖^2/2)) (1+M) ∧
      Weak μ (fun ω => Z ω - (2:ℝ) • B ω) 3 := by
  obtain ⟨f,hf,hb,hr⟩ := repair_laplace hZ hM h
  have hB : Measurable (f ∘ Z) := hf.measurable.comp hZ
  refine ⟨f ∘ Z, hB, hb, ?_⟩
  rw [show (3:ℝ) = 3*1 by ring]
  apply Weak.of_laplace (X := fun ω => Z ω - (2:ℝ) • (f ∘ Z) ω) (by fun_prop) zero_lt_one
  intro v hv t
  have hh := hr (t • v)
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs] at hh
  simpa only [Function.comp_apply, div_one] using hh

end HD001
