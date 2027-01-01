import HD001.Oscillation

/-!
Extended expectations for every subset, including unbounded sets.
The finite-expectation version and its integrability certificates live in Main.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real FoML.ToMathlib
open scoped ENNReal Classical RealInnerProductSpace

namespace HD001

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m n : ℕ} {K : ℝ} {A : Fin n → Ω → Vec m} {T : Set (Vec n)}

/-- Actual extended supremum. The empty one is zero. -/
def extSup (T : Set (Vec n)) (f : Vec n → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ x : T, ENNReal.ofReal (f x.1 ω)

omit [MeasurableSpace Ω] in
private theorem extSup_mono {S : Set (Vec n)} (hs : S ⊆ T) (f : Vec n → Ω → ℝ) :
    extSup S f ≤ extSup T f := by
  intro ω
  exact iSup_le fun x : S => le_iSup (fun y : T => ENNReal.ofReal (f y.1 ω)) ⟨x.1,hs x.2⟩

omit [MeasurableSpace Ω] in
private theorem extSup_eq (hT : Bornology.IsBounded T) {f : Vec n → Ω → ℝ}
    (hc : ∀ ω, Continuous fun x => f x ω) :
    extSup T f = fun ω => ENNReal.ofReal (supT T f ω) := by
  funext ω
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp [extSup, supT, iSup_of_empty', Real.sSup_empty]
  haveI : Nonempty T := hn.to_subtype
  have hbd : BddAbove (Set.range (fun x : T => f x.1 ω)) := by
    rw [← Set.image_eq_range (fun x => f x ω)]
    exact (hT.isCompact_closure.bddAbove_image (hc ω).continuousOn).mono
      (Set.image_mono subset_closure)
  apply le_antisymm
  · apply iSup_le
    intro x
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbd x)
  by_cases ht : extSup T f ω = ⊤
  · rw [ht]
    exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  exact ciSup_le fun x : T => (ENNReal.ofReal_le_iff_le_toReal ht).mp
    (le_iSup (fun y : T => ENNReal.ofReal (f y.1 ω)) x)

private theorem ext_integral (hT : Bornology.IsBounded T) {f : Vec n → Ω → ℝ}
    (hc : ∀ ω, Continuous fun x => f x ω) (hp : ∀ x ω, 0 ≤ f x ω)
    (hi : Integrable (supT T f) μ) :
    (∫⁻ ω, extSup T f ω ∂μ) = ENNReal.ofReal (∫ ω, supT T f ω ∂μ) := by
  rw [extSup_eq hT hc]
  refine (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => ?_)).symm
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simp [supT, iSup_of_empty', Real.sSup_empty]
  obtain ⟨x,hx⟩ := hn
  have hbd : BddAbove (Set.range (fun x : T => f x.1 ω)) := by
    rw [← Set.image_eq_range (fun x => f x ω)]
    exact (hT.isCompact_closure.bddAbove_image (hc ω).continuousOn).mono
      (Set.image_mono subset_closure)
  exact (hp x ω).trans (le_ciSup hbd ⟨x,hx⟩)

private def truncSet (T : Set (Vec n)) (k : ℕ) :=
  T ∩ Metric.closedBall 0 (k : ℝ)

private theorem trunc_bdd (T : Set (Vec n)) (k : ℕ) :
    Bornology.IsBounded (truncSet T k) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_right

omit [MeasurableSpace Ω] in
private theorem trunc_inc (T : Set (Vec n)) (f : Vec n → Ω → ℝ) :
    Monotone (fun k => extSup (truncSet T k) f) := by
  intro i j hij
  apply extSup_mono
  intro x hx
  exact ⟨hx.1,Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij) hx.2⟩

omit [MeasurableSpace Ω] in
private theorem trunc_exhaust (T : Set (Vec n)) (f : Vec n → Ω → ℝ) :
    extSup T f = fun ω => ⨆ k, extSup (truncSet T k) f ω := by
  funext ω
  apply le_antisymm
  · apply iSup_le
    intro x
    obtain ⟨k,hk⟩ := exists_nat_ge ‖x.1‖
    have hx : x.1 ∈ truncSet T k := ⟨x.2,by simpa [Metric.mem_closedBall] using hk⟩
    apply le_iSup_of_le k
    exact le_iSup (fun y : truncSet T k => ENNReal.ofReal (f y.1 ω)) ⟨x.1,hx⟩
  exact iSup_le fun k => extSup_mono (S := truncSet T k) Set.inter_subset_left f ω

variable [IsProbabilityMeasure μ]

/-- Plan–Vershynin, Conjecture 6.1 with the literal quantifier over all
sets in extended nonnegative expectations. Multiplication uses 0 times infinity = 0. -/
theorem planVershynin_allSets (hK : 0 ≤ K) (hm : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ)
    (hc : ∀ i, (∫ ω, A i ω ∂μ) = 0)
    (hp : ∀ i, ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪A i ω,v⟫) K)
    (T : Set (Vec n)) :
    Measurable (extSup T (errorNorm A)) ∧
    Measurable (extSup T (fun x g => |lin x g|)) ∧
    (∫⁻ ω, extSup T (errorNorm A) ω ∂μ) ≤ ENNReal.ofReal (universal*K) *
      (∫⁻ g, extSup T (fun x g => |lin x g|) g ∂stdGaussianPi n) := by
  let f : Vec n → (Fin n → ℝ) → ℝ := fun x g => |lin x g|
  have hf : ∀ g, Continuous fun x => f x g := fun g => (lin_continuous g).abs
  have he := errorNorm_continuous A
  have h := fun k => planVershynin_certified hK hm hi hc hp (trunc_bdd T k)
  have eme (k : ℕ) : Measurable (extSup (truncSet T k) (errorNorm A)) := by
    rw [extSup_eq (trunc_bdd T k) he]
    exact (h k).2.2.1.ennreal_ofReal
  have gme (k : ℕ) : Measurable (extSup (truncSet T k) f) := by
    rw [extSup_eq (trunc_bdd T k) hf]
    exact (h k).2.1.ennreal_ofReal
  refine ⟨?_,?_,?_⟩
  · rw [trunc_exhaust]
    exact Measurable.iSup eme
  · rw [trunc_exhaust]
    exact Measurable.iSup gme
  rw [trunc_exhaust T (errorNorm A),lintegral_iSup eme (trunc_inc T (errorNorm A))]
  apply iSup_le
  intro k
  obtain ⟨hu,_,_,hg,hb⟩ := h k
  calc
    _ = ENNReal.ofReal (∫ ω, uniformError A (truncSet T k) ω ∂μ) :=
      ext_integral (trunc_bdd T k) he (fun _ _ => abs_nonneg _) hb.integ
    _ ≤ ENNReal.ofReal (universal*K*gamma (truncSet T k)) := ENNReal.ofReal_le_ofReal hb.le
    _ = ENNReal.ofReal (universal*K) * (∫⁻ g, extSup (truncSet T k) f g ∂stdGaussianPi n) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hu.le hK),
        ext_integral (trunc_bdd T k) hf (fun _ _ => abs_nonneg _) hg]
      rfl
    _ ≤ _ := mul_le_mul_right (lintegral_mono
      (extSup_mono (S := truncSet T k) Set.inter_subset_left f)) _

/-- Full statement with both extended suprema, the Euclidean diagonal and
the Gaussian law expanded. No boundedness, nonemptiness or Borel hypothesis on T. -/
theorem planVershynin_allSets_expanded (hK : 0 ≤ K) (hm : ∀ i, Measurable (A i))
    (hi : iIndepFun A μ)
    (hc : ∀ i, (∫ ω, A i ω ∂μ) = 0)
    (hp : ∀ i, ∀ v : Vec m, ‖v‖ = 1 → PsiTwoLE μ (fun ω => ⟪A i ω,v⟫) K)
    (T : Set (Vec n)) :
    (∫⁻ ω, ⨆ x : T, ENNReal.ofReal
      |‖∑ i, x.1 i • A i ω‖ - ‖(WithLp.toLp 2 (fun i => x.1 i * ‖A i ω‖) : Vec n)‖| ∂μ) ≤
    ENNReal.ofReal (universal*K) * (∫⁻ g, ⨆ x : T, ENNReal.ofReal |∑ i, x.1 i * g i|
      ∂(Measure.pi (fun _ : Fin n => gaussianReal 0 1))) :=
  (planVershynin_allSets hK hm hi hc hp T).2.2

end HD001
