import HD001.MixtureAlgebra

/-!
Repair a directional Laplace bound with a fixed prefactor. The estimator
uses a deterministic prior chosen within 1/(16M) of the largest expected
logarithm among finite mixtures. There is no limiting optimizer assumption.
-/

noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace

namespace HD001
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Z : Ω → H} {M : ℝ}

/-- A Laplace bound with a possibly very large, direction-independent prefactor. -/
def Offset (μ : Measure Ω) (Z : Ω → H) (M : ℝ) : Prop :=
  ∀ b : H, Bound μ (fun ω => Real.exp (2 * ⟪Z ω,b⟫ - ‖b‖^2)) M

namespace Prior

theorem F_square (p : Prior H) (hZ : Measurable Z) (hM : 1 ≤ M) (h : Offset μ Z M) :
    Bound μ (fun ω => p.F (Z ω) ^ 2) (4*M) := by
  have hm := p.avg_bound (f := fun ω b => Real.exp (2 * ⟪Z ω,b⟫ - ‖b‖^2)) h
  apply ((Bound.const μ 2).add (hm.mul (by norm_num : (0:ℝ) ≤ 2))).mono (by linarith : 2+2*M ≤ 4*M)
    |>.subfn (by fun_prop) (fun _ => sq_nonneg _)
  intro ω
  have hs : p.avg (kernel (Z ω)) ^ 2 ≤
      p.avg (fun b => Real.exp (2 * ⟪Z ω,b⟫ - ‖b‖^2)) := by
    apply (p.sq_avg_le _).trans
    apply p.avg_mono
    intro b
    rw [kernel, sq, ← Real.exp_add, Real.exp_le_exp]
    linarith [sq_nonneg ‖b‖]
  unfold F
  nlinarith [sq_nonneg (p.avg (kernel (Z ω))-1)]

theorem F_log (p : Prior H) (hZ : Measurable Z) (hM : 1 ≤ M) (h : Offset μ Z M) :
    Bound μ (fun ω => Real.log (p.F (Z ω))) (4*M) := by
  apply (p.F_square hZ hM h).subfn (by fun_prop) (fun _ => Real.log_nonneg (p.F_ge _))
  intro ω
  exact (Real.log_le_self (p.F_pos _).le).trans (by nlinarith [p.F_ge (Z ω)])

private theorem log_growth {a b t : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Real.log a + t * (b/a - 1) - 2*t^2 * (b^2+1) ≤ Real.log (t*b+(1-t)*a) := by
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have h0 := div_nonneg hbp.le hap.le
  have h1 := div_le_self hbp.le ha
  let x := t * (b/a-1)
  have hx : -(1/2:ℝ) ≤ x := by dsimp [x]; nlinarith
  have hy : 0 < 1+x := by linarith
  have hlg : x - 2*x^2 ≤ Real.log (1+x) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hy)
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ hy]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2*x+1 by linarith)]
  have hsq : x^2 ≤ t^2*(b^2+1) := by
    dsimp only [x]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith
  have heq : t*b+(1-t)*a = a*(1+x) := by dsimp [x]; field_simp; ring
  rw [heq, Real.log_mul hap.ne' hy.ne']
  change Real.log a + x - 2*t^2 * (b^2+1) ≤ _
  linarith

theorem good_prior (hZ : Measurable Z) (hM : 1 ≤ M) (h : Offset μ Z M) :
    ∃ p : Prior H, ∀ q : Prior H,
      Bound μ (fun ω => q.F (Z ω) / p.F (Z ω)) 3 := by
  let J (p : Prior H) := ∫ ω, Real.log (p.F (Z ω)) ∂μ
  have htop : BddAbove (Set.range J) := by
    refine ⟨4*M, ?_⟩
    rintro _ ⟨q,rfl⟩
    exact (q.F_log hZ hM h).le
  have hn : (Set.range J).Nonempty := ⟨_, ⟨atom (0 : H), rfl⟩⟩
  have hMp : 0 < M := by linarith
  let t := 1/(16*M)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  have htm : t*M = 1/16 := by dsimp [t]; field_simp
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ ht)
  refine ⟨p, fun q => ?_⟩
  let r := mix t ht.le (by linarith) q p
  have hnear : J r ≤ J p + t := by
    have hr : J r ≤ sSup (Set.range J) := le_csSup htop ⟨r, rfl⟩
    linarith
  let R (ω : Ω) := q.F (Z ω) / p.F (Z ω)
  have hq := q.F_square hZ hM h
  have hR : Bound μ R (4*M) := by
    apply hq.subfn (by fun_prop)
      (fun ω => div_nonneg (q.F_pos _).le (p.F_pos _).le)
    intro ω
    exact (div_le_self (q.F_pos _).le (p.F_ge _)).trans (by nlinarith [q.F_ge (Z ω)])
  refine ⟨hR.integ, ?_⟩
  have hJp := (p.F_log hZ hM h).integ
  have hJr := (r.F_log hZ hM h).integ
  have hi : Integrable (fun ω => t*(R ω-1)) μ := (hR.integ.sub (integrable_const (1:ℝ))).const_mul t
  have hg : Integrable (fun ω => 2*t^2 * (q.F (Z ω)^2+1)) μ :=
    (hq.integ.add (integrable_const (1:ℝ))).const_mul (2*t^2)
  have hmono : (∫ ω, Real.log (p.F (Z ω)) + t*(R ω-1) -
      2*t^2 * (q.F (Z ω)^2+1) ∂μ) ≤ J r := by
    apply integral_mono ((hJp.add hi).sub hg) hJr
    intro ω
    dsimp only [r,R]
    rw [F_mix]
    exact log_growth (p.F_ge _) (q.F_ge _) ht.le ht'
  rw [integral_sub (hJp.fun_add hi) hg, integral_add hJp hi, integral_const_mul,
    integral_sub hR.integ (integrable_const _), integral_const_mul,
    integral_add hq.integ (integrable_const _)] at hmono
  simp only [integral_const, probReal_univ, one_smul] at hmono
  change J p + t * ((∫ ω, R ω ∂μ) - 1) -
      2*t^2*((∫ ω, q.F (Z ω)^2 ∂μ)+1) ≤ J r at hmono
  have hsmall : 2*t^2*((∫ ω, q.F (Z ω)^2 ∂μ)+1) ≤ t := by
    calc
      _ ≤ 2*t^2*(5*M) := mul_le_mul_of_nonneg_left (by linarith [hq.le]) (by positivity)
      _ = 10*t*(t*M) := by ring
      _ ≤ t := by rw [htm]; linarith
  change (∫ ω, R ω ∂μ) ≤ 3
  apply le_of_mul_le_mul_left _ ht
  linarith

end Prior

/-- Simultaneous control of the Euclidean displacement and all residual
Laplace transforms by a continuous deterministic function of the observed input. -/
theorem repair_laplace (hZ : Measurable Z) (hM : 1 ≤ M) (h : Offset μ Z M) :
    ∃ B : H → H, Continuous B ∧
      Bound μ (fun ω => Real.exp (‖B (Z ω)‖^2/2)) (1+M) ∧
      ∀ u : H, Bound μ (fun ω =>
        Real.exp (⟪Z ω - (2:ℝ) • B (Z ω),u⟫ - ‖u‖^2)) 6 := by
  obtain ⟨p,hp⟩ := Prior.good_prior hZ hM h
  refine ⟨p.center, p.center_continuous, ?_, ?_⟩
  · have hb := p.avg_bound (f := fun ω b =>
        Real.exp (2 * ⟪Z ω,(1/2:ℝ) • b⟫ - ‖(1/2:ℝ) • b‖^2)) (fun b => h _)
    exact ((Bound.const μ 1).add hb).subfn (by fun_prop)
      (fun ω => (Real.exp_pos _).le) (fun ω => p.center_ineq (Z ω))
  · intro u
    have hq := (hp (p.candidate u)).mul (by norm_num : (0:ℝ) ≤ 2)
    exact (hq.mono (by norm_num : (2:ℝ)*3 ≤ 6)).subfn (by fun_prop)
      (fun ω => (Real.exp_pos _).le) (fun ω => p.shift_ineq (Z ω) u)

end HD001
