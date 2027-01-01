import HD001.Anchors
import HD001.FairCut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! From the Luxemburg psi-two assumption to independent masked processes. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace NNReal

namespace HD001

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {K : ℝ} {A : Fin n → Ω → Vec m}

private theorem exp_remainder (z : ℝ) :
    Real.exp z ≤ 1 + z + z^2 * Real.exp |z| := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  have h1 : Real.exp z - 1 ≤ z * Real.exp z := by linarith
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    linarith [mul_le_mul_of_nonneg_left h1 hz]
  · have hi : 1 ≤ Real.exp |z| := Real.one_le_exp_iff.mpr (abs_nonneg _)
    linarith [mul_le_mul_of_nonpos_left (Real.add_one_le_exp z) hz,
      mul_le_mul_of_nonneg_left hi (sq_nonneg z)]

private theorem exp_two_scale (a y : ℝ) :
    Real.exp (a*y) ≤ 1 + a*y + (2*a^2*Real.exp (a^2/2))*Real.exp (y^2) := by
  apply (exp_remainder (a*y)).trans
  apply add_le_add le_rfl
  have h : |a*y| ≤ a^2/2 + y^2/2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (a-y),sq_nonneg (a+y)]
  have hy : y^2 ≤ 2 * Real.exp (y^2/2) := by linarith [Real.add_one_le_exp (y^2/2)]
  calc
    _ = a^2 * y^2 * Real.exp |a*y| := by ring
    _ ≤ a^2 * (2*Real.exp (y^2/2)) * Real.exp (a^2/2+y^2/2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy (sq_nonneg _)) (Real.exp_le_exp.mpr h)
        (Real.exp_pos _).le (by positivity)
    _ = 2*a^2*Real.exp (a^2/2+y^2) := by
      rw [show a^2/2+y^2 = y^2/2+(a^2/2+y^2/2) by ring,Real.exp_add (y^2/2)]
      ring
    _ = _ := by rw [Real.exp_add]; ring

private theorem exp_bound_scalar (a : ℝ) :
    1 + 0 + (2*a^2*Real.exp (a^2/2))*2 ≤ Real.exp (5*a^2) := by
  have h1 := Real.one_le_exp_iff.mpr (show 0 ≤ a^2/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*a^2))
    (Real.exp_pos (a^2/2)).le
  have h3 : Real.exp (4*a^2) * Real.exp (a^2/2) ≤ Real.exp (5*a^2) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [sq_nonneg a]
  linarith

def squareScale (t : ℝ) : ℝ≥0 := ⟨t^2, sq_nonneg t⟩

def varianceScale (K : ℝ) : ℝ≥0 := ⟨10*K^2,by positivity⟩

theorem mgf_of_square {X : Ω → ℝ} (hK : 0 < K) (hm : Measurable X)
    (hi : Integrable X μ) (hc : (∫ ω, X ω ∂μ) = 0)
    (h : Bound μ (fun ω => Real.exp ((X ω/K)^2)) 2) :
    HasSubgaussianMGF X (varianceScale K) μ := by
  have hh (t : ℝ) : Bound μ (fun ω => Real.exp (t*X ω))
      (Real.exp ((varianceScale K : ℝ)*t^2/2)) := by
    have hz : Bound μ (fun ω => t*X ω) 0 := by
      exact ⟨hi.const_mul t,by rw [integral_const_mul,hc,mul_zero]⟩
    have ha := ((Bound.const μ 1).add hz).add (h.mul
      (show 0 ≤ 2*(t*K)^2*Real.exp ((t*K)^2/2) by positivity))
    have hb : Real.exp (5*(t*K)^2) = Real.exp ((varianceScale K : ℝ)*t^2/2) := by
      change _ = Real.exp ((10*K^2)*t^2/2)
      congr 1
      ring
    apply (ha.mono ((exp_bound_scalar (t*K)).trans_eq hb)).subfn
      (by fun_prop) (fun ω => (Real.exp_pos _).le)
    intro ω
    have he : t*K*(X ω/K) = t*X ω := by field_simp
    simpa only [he] using exp_two_scale (t*K) (X ω/K)
  exact ⟨fun t => (hh t).integ, fun t => (hh t).le⟩

/-- Unit directions are deterministic. Column lengths may depend arbitrarily
on column directions. Centering and integrability refer to the vector law. -/
structure Columns (μ : Measure Ω) (K : ℝ) (A : Fin n → Ω → Vec m) : Prop where
  pos : 0 < K
  meas : ∀ i, Measurable (A i)
  indep : iIndepFun A μ
  integ : ∀ i, Integrable (A i) μ
  center : ∀ i, (∫ ω, A i ω ∂μ) = 0
  psi : ∀ i, ∀ v : Vec m, ‖v‖ = 1 →
    Bound μ (fun ω => Real.exp ((⟪A i ω,v⟫/K)^2)) 2

def imageSum (A : Fin n → Ω → Vec m) (s : Finset (Fin n)) (x : Vec n) (ω : Ω) : Vec m :=
  ∑ i ∈ s, x i • A i ω

omit [MeasurableSpace Ω] in
@[simp] theorem imageSum_zero (A : Fin n → Ω → Vec m) (s : Finset (Fin n)) (ω : Ω) :
    imageSum A s 0 ω = 0 := by simp [imageSum]

namespace Columns

omit [IsProbabilityMeasure μ] in
theorem imageMeas (h : Columns μ K A) (s : Finset (Fin n)) (x : Vec n) :
    Measurable (imageSum A s x) := by
  unfold imageSum
  exact Finset.measurable_sum _ fun i _ => by have := h.meas i; fun_prop

theorem mgf (h : Columns μ K A) (i : Fin n) (v : Vec m) (hv : ‖v‖ = 1) :
    HasSubgaussianMGF (fun ω => ⟪A i ω,v⟫) (varianceScale K) μ := by
  apply mgf_of_square h.pos (by have := h.meas i; fun_prop)
    ((h.integ i).inner_const v) _ (h.psi i v hv)
  simp_rw [real_inner_comm v (A i _)]
  rw [integral_inner (h.integ i), h.center, inner_zero_right]

theorem mgfSum (h : Columns μ K A) (s : Finset (Fin n)) (x : Vec n)
    (v : Vec m) (hv : ‖v‖ = 1) :
    HasSubgaussianMGF (fun ω => ⟪imageSum A s x ω,v⟫)
      (∑ i ∈ s, squareScale (x i) * varianceScale K) μ := by
  have hind : iIndepFun (fun i ω => x i * ⟪A i ω,v⟫) μ :=
    h.indep.comp (γ := fun _ => ℝ) (fun i a => x i * ⟪a,v⟫) (fun i => by fun_prop)
  have hh := HasSubgaussianMGF.sum_of_iIndepFun hind
    (s := s) (c := fun i => squareScale (x i)*varianceScale K)
    (fun i _ => (h.mgf i v hv).const_mul (x i))
  refine hh.congr (ae_of_all _ fun ω => ?_)
  simp [imageSum,sum_inner,real_inner_smul_left]

theorem weak_image (h : Columns μ K A) (s : Finset (Fin n)) (x : Vec n) :
    Weak μ (imageSum A s x) (9*K*‖x‖) := by
  by_cases h0 : x = 0
  · subst x
    simp only [norm_zero, mul_zero]
    have he : imageSum A s 0 = (fun _ => 0) := funext (imageSum_zero _ _)
    rw [he]
    exact Weak.zero le_rfl
  have hk := h.pos
  have hx := norm_pos_iff.mpr h0
  let D := 3*K*‖x‖
  have hd : 0 < D := by unfold D; positivity
  rw [show 9*K*‖x‖ = 3*D by unfold D; ring]
  apply Weak.of_laplace (h.imageMeas s x) hd
  intro v hv t
  let c := ∑ i ∈ s, squareScale (x i)*varianceScale K
  have hc : (c:ℝ) ≤ 2*D^2 := by
    have h1 : (∑ i ∈ s, (x i)^2) ≤ ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have he : (c:ℝ) = (∑ i ∈ s,(x i)^2) * (10*K^2) := by
      unfold c
      rw [NNReal.coe_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    rw [he]
    unfold D
    linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 10*K^2),
      mul_nonneg (sq_nonneg K) (sq_nonneg ‖x‖)]
  have hm := h.mgfSum s x v hv
  have hb : Bound μ (fun ω => Real.exp (t/D * ⟪imageSum A s x ω,v⟫))
      (Real.exp ((c:ℝ)*(t/D)^2/2)) :=
    ⟨hm.integrable_exp_mul _,hm.mgf_le _⟩
  have ml : Real.exp (-t^2)*Real.exp ((c:ℝ)*(t/D)^2/2) ≤ 6 := by
    apply le_trans _ (by norm_num : (1:ℝ) ≤ 6)
    rw [← Real.exp_add,Real.exp_le_one_iff]
    have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg (t/D))
    rw [show 2*D^2*(t/D)^2 = 2*t^2 by field_simp] at h1
    linarith
  apply ((hb.mul (Real.exp_pos (-t^2)).le).mono ml).subfn
    (by have := h.imageMeas s x; fun_prop) (fun _ => (Real.exp_pos _).le)
  intro ω
  rw [← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem process {S : Finset (Vec n)} (h : Columns μ K A) (s : Finset (Fin n)) :
    Process μ (9*K) (imageSum A s) S := by
  have hk := h.pos
  refine ⟨by positivity, fun x _ => h.imageMeas s x, fun x _ y _ => ?_⟩
  have he : (fun ω => imageSum A s x ω - imageSum A s y ω) = imageSum A s (x-y) := by
    funext ω
    simp [imageSum,sub_smul,sum_sub_distrib]
  rw [he,dist_eq_norm]
  exact h.weak_image s (x-y)

end Columns
end HD001
