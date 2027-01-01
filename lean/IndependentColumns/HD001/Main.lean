import HD001.Arbitrary
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
HD-001. The actual column radii are used in the diagonal. The input
set is an arbitrary deterministic bounded subset of Euclidean space.
The constant is absolute, including as K tends to zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Filter FoML.ToMathlib
open scoped Topology RealInnerProductSpace Classical

namespace HD001

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m n : ℕ} {K : ℝ} {A : Fin n → Ω → Vec m} {T : Set (Vec n)}

/-- Admissible positive scales in the Luxemburg psi-two definition. -/
def scales (μ : Measure Ω) (X : Ω → ℝ) : Set ℝ :=
  {r | 0 < r ∧ Bound μ (fun ω => Real.exp ((X ω / r)^2)) 2}

/-- Nonemptiness excludes the default real value of an empty infimum. -/
def PsiTwoLE (μ : Measure Ω) (X : Ω → ℝ) (K : ℝ) : Prop :=
  (scales μ X).Nonempty ∧ sInf (scales μ X) ≤ K

omit [IsProbabilityMeasure μ] in
theorem PsiTwoLE.above {X : Ω → ℝ} (h : PsiTwoLE μ X K)
    (hm : Measurable X) {r : ℝ} (hr : K < r) :
    Bound μ (fun ω => Real.exp ((X ω/r)^2)) 2 := by
  obtain ⟨u,⟨hu,hb⟩,hur⟩ := exists_lt_of_csInf_lt h.1 (lt_of_le_of_lt h.2 hr)
  exact hb.subfn (by fun_prop) (fun _ => (Real.exp_pos _).le) fun ω => by
    rw [Real.exp_le_exp,div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ hu.le hur.le _)

omit [IsProbabilityMeasure μ] in
/-- Finite-dimensional integrability follows from the directional
Luxemburg hypothesis, even before using the mean-zero assumption. -/
theorem integrable_of_psiTwo {Y : Ω → Vec m} (hm : Measurable Y)
    (hp : ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪Y ω,v⟫) K) :
    Integrable Y μ := by
  apply Integrable.of_eval_piLp
  intro i
  have h := hp (EuclideanSpace.single i 1) (by simp)
  simp only [EuclideanSpace.inner_single_right,one_mul,conj_trivial] at h
  obtain ⟨r,hr,hb⟩ := h.1
  apply (hb.integ.const_mul r).mono' (by fun_prop)
  filter_upwards with ω
  change ‖Y ω i‖ ≤ r * Real.exp ((Y ω i / r)^2)
  rw [Real.norm_eq_abs,mul_comm,← div_le_iff₀ hr,← abs_of_pos hr,← abs_div]
  rw [abs_of_pos hr]
  set y := Y ω i / r
  refine le_trans ?_ (Real.add_one_le_exp (y^2))
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (y-1/2),sq_nonneg (y+1/2)]

/-- Plan and Vershynin, *Random matrices acting on sets: Independent
columns*, arXiv:2502.16827v2, Conjecture 6.1, for arbitrary bounded T.
The conclusion includes existence of both integrals. -/
theorem planVershynin (hK : 0 ≤ K) (hm : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ)
    (hc : ∀ i, (∫ ω, A i ω ∂μ) = 0)
    (hp : ∀ i, ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪A i ω,v⟫) K)
    (hT : Bornology.IsBounded T) :
    Integrable (gaussianSup T) (stdGaussianPi n) ∧
    Bound μ (uniformError A T) (universal*K*gamma T) := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · have hg : gaussianSup (∅ : Set (Vec n)) = fun _ => 0 := by
      funext g
      rw [gaussianSup,supT,iSup_of_empty',Real.sSup_empty]
    have he : uniformError A ∅ = fun _ => 0 := by
      funext ω
      rw [uniformError,supT,iSup_of_empty',Real.sSup_empty]
    simp only [gamma,hg,he,integral_zero,mul_zero]
    exact ⟨integrable_const _,Bound.const _ _⟩
  have hh (r : ℝ) (hr : K < r) : Bound μ (uniformError A T) (universal*r*gamma T) := by
    have ha : Columns μ r A := by
      refine ⟨lt_of_le_of_lt hK hr,hm,hi,fun i => integrable_of_psiTwo (hm i) (hp i),hc,?_⟩
      intro i v hv
      exact (hp i v hv).above (by have := hm i; fun_prop) hr
    exact ha.arbitrary hT hn
  refine ⟨gaussianSup_integrable hT hn, (hh (K+1) (by linarith)).integ,?_⟩
  have ht : Tendsto (fun r : ℝ => universal*r*gamma T) (𝓝[>] K) (𝓝 (universal*K*gamma T)) :=
    (show Continuous (fun r : ℝ => universal*r*gamma T) by fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hh r hr).le

/-- Direct display of the two suprema, the Euclidean diagonal and the
standard Gaussian product law, without any surrogate or finite model. -/
theorem planVershynin_expanded (hK : 0 ≤ K) (hm : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ)
    (hc : ∀ i, (∫ ω, A i ω ∂μ) = 0)
    (hp : ∀ i, ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪A i ω,v⟫) K)
    (hT : Bornology.IsBounded T) :
    (∫ ω, ⨆ x : T,
      |‖∑ i, x.1 i • A i ω‖ - ‖(WithLp.toLp 2 (fun i => x.1 i * ‖A i ω‖) : Vec n)‖| ∂μ) ≤
    universal*K * ∫ g, ⨆ x : T, |∑ i, x.1 i * g i|
      ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
  (planVershynin hK hm hi hc hp hT).2.le

/-- The positive numerical constant, ordinary measurability, both
integrability statements and the registered inequality together. -/
theorem planVershynin_certified (hK : 0 ≤ K) (hm : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ)
    (hc : ∀ i, (∫ ω, A i ω ∂μ) = 0)
    (hp : ∀ i, ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪A i ω,v⟫) K)
    (hT : Bornology.IsBounded T) :
    0 < universal ∧ Measurable (gaussianSup T) ∧ Measurable (uniformError A T) ∧
    Integrable (gaussianSup T) (stdGaussianPi n) ∧
    Bound μ (uniformError A T) (universal*K*gamma T) := by
  have ha : Columns μ (K+1) A := by
    refine ⟨by linarith,hm,hi,fun i => integrable_of_psiTwo (hm i) (hp i),hc,?_⟩
    intro i v hv
    exact (hp i v hv).above (by have := hm i; fun_prop) (by linarith)
  obtain ⟨hg,he⟩ := ha.suprema_measurable hT
  exact ⟨universal_pos,hg,he,planVershynin hK hm hi hc hp hT⟩

end HD001
