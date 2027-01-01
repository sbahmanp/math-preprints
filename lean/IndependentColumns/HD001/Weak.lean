import HD001.Budget

/-!
Directional budget estimates. The projection lemmas use actual product measures.
-/

noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace NNReal

namespace HD001

variable {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- A directional bound. The same budget need not work for different directions.
Projection onto an independent random direction is proved below by Fubini. -/
def Weak [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Ω) (X : Ω → H) (D : ℝ) : Prop :=
  ∀ v : H, ‖v‖ = 1 → ∃ b : Budget μ, ∀ ω, |⟪X ω,v⟫| ≤ D * (1 + b.cost ω)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X Y : Ω → H} {D E : ℝ}

namespace Weak

theorem dir (h : Weak μ X D) (v : H) [IsProbabilityMeasure μ] :
    ∃ b : Budget μ, ∀ ω, |⟪X ω,v⟫| ≤ D * (1 + b.cost ω) * ‖v‖ := by
  by_cases h0 : v = 0
  · exact ⟨Budget.basic μ, fun ω => by simp [h0]⟩
  have hp := norm_pos_iff.mpr h0
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨b,hb⟩ := h _ hu
  refine ⟨b, fun ω => ?_⟩
  have hz := hb ω
  rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div, div_le_iff₀ hp] at hz
  exact hz

theorem mono (h : Weak μ X D) (hle : D ≤ E) : Weak μ X E := by
  intro v hv
  obtain ⟨b,hb⟩ := h v hv
  exact ⟨b, fun ω => (hb ω).trans
    (mul_le_mul_of_nonneg_right hle (by linarith [b.nonneg ω]))⟩

theorem zero [IsProbabilityMeasure μ] (h : 0 ≤ D) : Weak μ (fun _ => (0 : H)) D :=
  fun _ _ => ⟨Budget.basic μ, fun ω => by
    rw [inner_zero_left, abs_zero]
    exact mul_nonneg h (by linarith [(Budget.basic μ).nonneg ω])⟩

theorem neg (h : Weak μ X D) : Weak μ (fun ω => -X ω) D := by
  intro v hv
  obtain ⟨b,hb⟩ := h v hv
  exact ⟨b, fun ω => by rw [inner_neg_left, abs_neg]; exact hb ω⟩

theorem smul (h : Weak μ X D) {c : ℝ} (hc : 0 ≤ c) :
    Weak μ (fun ω => c • X ω) (c * D) := by
  intro v hv
  obtain ⟨b,hb⟩ := h v hv
  refine ⟨b, fun ω => ?_⟩
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb ω) hc

theorem add (h : Weak μ X D) (g : Weak μ Y E) (hd : 0 ≤ D) (he : 0 ≤ E) :
    Weak μ (fun ω => X ω + Y ω) (2 * (D+E)) := by
  intro v hv
  obtain ⟨a,ha⟩ := h v hv
  obtain ⟨b,hb⟩ := g v hv
  refine ⟨a.pair b, fun ω => ?_⟩
  obtain ⟨h₁,h₂⟩ := Budget.pair_cost a b ω
  rw [inner_add_left]
  apply (abs_add_le _ _).trans
  apply (add_le_add (ha ω) (hb ω)).trans
  have h0 := (a.pair b).nonneg ω
  nlinarith [mul_le_mul_of_nonneg_left h₁ hd, mul_le_mul_of_nonneg_left h₂ he,
    mul_nonneg hd h0, mul_nonneg he h0]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private def price (D : ℝ) (x y : H) : ℝ :=
  Real.exp ((max 0 (|⟪x,y⟫|/(D * ‖y‖) - 1))^2)

private theorem price_bound (h : Weak μ X D) (hm : Measurable X) (hD : 0 < D)
    (v : H) : Bound μ (fun ω => price D (X ω) v) 64 := by
  obtain ⟨b,hb⟩ := h.dir v
  apply b.avg.subfn (by fun_prop) (fun _ => (Real.exp_pos _).le)
  intro ω
  have hz : |⟪X ω,v⟫|/(D * ‖v‖) - 1 ≤ b.cost ω := by
    by_cases h0 : v = 0
    · simp only [h0, norm_zero, mul_zero, div_zero]; linarith [b.nonneg ω]
    rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hD (norm_pos_iff.mpr h0))]
    linarith [hb ω]
  rw [← b.exp_cost_sq ω, Real.exp_le_exp]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (b.nonneg ω) hz) _

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem of_price {x y : H} {z : ℝ} (_hz : 1 ≤ z) (hD : 0 < D)
    (e : price D x y = z) : |⟪x,y⟫| ≤ D * (1 + √(Real.log z)) * ‖y‖ := by
  by_cases h0 : y = 0
  · simp [h0]
  have h : |⟪x,y⟫|/(D * ‖y‖) - 1 ≤ √(Real.log z) := by
    rw [← e, price, Real.log_exp, Real.sqrt_sq (le_max_left _ _)]
    exact le_max_right _ _
  rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos hD (norm_pos_iff.mpr h0))] at h
  linarith

theorem product (h : Weak μ X D) (hX : Measurable X) (hD : 0 < D)
    {V : Ω' → H} (hV : Measurable V) :
    ∃ b : Budget (μ.prod ν), ∀ p : Ω × Ω',
      |⟪X p.1,V p.2⟫| ≤ D * (1 + b.cost p) * ‖V p.2‖ := by
  let F : Ω × Ω' → ℝ := fun p => price D (X p.1) (V p.2)
  have hF : Measurable F := by unfold F price; fun_prop
  have h1 (p : Ω × Ω') : 1 ≤ F p := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hb : Bound (μ.prod ν) F 64 := Bound.prodLeft hF
    (fun p => zero_le_one.trans (h1 p)) fun y => h.price_bound hX hD (V y)
  let b : Budget (μ.prod ν) := ⟨F, h1, hF, hb⟩
  exact ⟨b, fun p => of_price (h1 p) hD rfl⟩

theorem productRight {V : Ω' → H} (h : Weak ν V D) (hV : Measurable V)
    (hD : 0 < D) (hX : Measurable X) :
    ∃ b : Budget (μ.prod ν), ∀ p : Ω × Ω',
      |⟪X p.1,V p.2⟫| ≤ D * (1 + b.cost p) * ‖X p.1‖ := by
  let F : Ω × Ω' → ℝ := fun p => price D (V p.2) (X p.1)
  have hF : Measurable F := by unfold F price; fun_prop
  have h1 (p : Ω × Ω') : 1 ≤ F p := Real.one_le_exp_iff.mpr (sq_nonneg _)
  have hb : Bound (μ.prod ν) F 64 := Bound.prod hF
    (fun p => zero_le_one.trans (h1 p)) (Bound.const μ _) fun x => h.price_bound hV hD (X x)
  let b : Budget (μ.prod ν) := ⟨F, h1, hF, hb⟩
  refine ⟨b, fun p => ?_⟩
  rw [real_inner_comm]
  exact of_price (h1 p) hD rfl

end Weak
end HD001
