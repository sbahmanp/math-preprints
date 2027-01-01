import HD001.Pathwise

/-!
An all-pairs extension of the signed cut argument. The average of
exponential tests on the individual cuts controls every pair, including
pairs with zero endpoint scale.
-/

noncomputable section
open Finset Real
open scoped RealInnerProductSpace

namespace HD001

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def productRatio (x y a b : H) : ℝ :=
  |⟪x,y⟫-⟪a,b⟫| / ((‖x‖+‖y‖)+(‖a‖+‖b‖))

theorem productRatio_nonneg (x y a b : H) : 0 ≤ productRatio x y a b := by
  unfold productRatio
  positivity

theorem productRatio_eq (x y a b : H) :
    |⟪x,y⟫-⟪a,b⟫| = productRatio x y a b * ((‖x‖+‖y‖)+(‖a‖+‖b‖)) := by
  by_cases h : (‖x‖+‖y‖)+(‖a‖+‖b‖) = 0
  · have hx := norm_eq_zero.mp (show ‖x‖ = 0 by
      linarith [norm_nonneg x,norm_nonneg y,norm_nonneg a,norm_nonneg b])
    have ha := norm_eq_zero.mp (show ‖a‖ = 0 by
      linarith [norm_nonneg x,norm_nonneg y,norm_nonneg a,norm_nonneg b])
    simp [hx,ha,productRatio]
  exact (div_mul_cancel₀ _ h).symm

/-- A scalar exponential test for a subgaussian upper deviation. -/
def testExp (L W D v : ℝ) : ℝ := Real.exp (((v/L)^2-W^2)/D^2)

theorem testExp_le {L W D v z : ℝ} (hl : 0 < L) (hd : 0 < D) (hv : 0 ≤ v)
    (h : v ≤ L/2*(W+D*z)) : testExp L W D v ≤ Real.exp (z^2) := by
  have h1 : v/L ≤ (W+D*z)/2 := by rw [div_le_iff₀ hl]; linarith
  have h2 := pow_le_pow_left₀ (div_nonneg hv hl.le) h1 2
  rw [testExp,Real.exp_le_exp,div_le_iff₀ (by positivity)]
  linarith [sq_nonneg (W-D*z),sq_nonneg W,sq_nonneg (D*z)]

private theorem testExp_tangent {L W D v b u : ℝ} (hl : 0 < L) (hd : 0 < D)
    (h : testExp L W D v ≤ b) :
    v^2 ≤ (L*(W+D*u))^2 - 2*L^2*W*D*u + (L*D)^2*(b*Real.exp (-(u^2))-1) := by
  have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(u^2))).le
  rw [testExp,← Real.exp_add] at h₁
  have h₂ := (Real.add_one_le_exp _).trans h₁
  have h₃ : (v/L)^2-W^2 ≤ D^2*(b*Real.exp (-(u^2)) - 1 + u^2) := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < D^2)]
    linarith
  rw [div_pow,sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < L^2)] at h₃
  linarith

omit [DecidableEq ι] in
private theorem sum_testExp {L W D u : ℝ} (hl : 0 < L) (hw : 0 ≤ W)
    (hd : 0 < D) (hu : 0 ≤ u) {v b : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, testExp L W D (v i) ≤ b i)
    (ht : ∑ i ∈ s, b i ≤ s.card * Real.exp (u^2)) :
    ∑ i ∈ s, v i ^ 2 ≤ s.card * (L*(W+D*u))^2 := by
  have hs := sum_le_sum (s := s) (fun i hi => testExp_tangent (u := u) hl hd (h i hi))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_sub_distrib,← Finset.sum_mul,
    sum_const,nsmul_eq_mul,mul_one] at hs
  have hx := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-(u^2))).le
  rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hx
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (L*D)) (sub_nonpos.mpr hx)
  linarith [show 0 ≤ (s.card:ℝ)*L^2*W*D*u by positivity]

def total (v : ι → H) (s : Finset ι) : ℝ := ‖maskedSum v s‖ + realizedEnergy v s

omit [DecidableEq ι] [InnerProductSpace ℝ H] in
theorem total_nonneg (v : ι → H) (s : Finset ι) : 0 ≤ total v s :=
  add_nonneg (norm_nonneg _) (sqrt_nonneg _)

private theorem mass_sq_sum_le (v : ι → H) (s : Finset ι) {e : ℝ}
    (he : total v s ≤ e) :
    ∑ t ∈ s.powerset, mass v s t ^ 2 ≤ (2:ℝ)^s.card * e^2 := by
  apply (mass_sq_sum v s).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (pow_le_pow_left₀ (total_nonneg _ _) he 2)
  unfold total
  linarith [mul_nonneg (norm_nonneg (maskedSum v s))
    (show 0 ≤ realizedEnergy v s from sqrt_nonneg _)]

private theorem pair_mass (v w : ι → H) (s : Finset ι) (e : ℝ)
    (he : total v s ≤ e) (he' : total w s ≤ e) :
    ∑ t ∈ s.powerset, (mass v s t+mass w s t)^2 ≤ 4*(2:ℝ)^s.card*e^2 := by
  have h (t : Finset ι) : (mass v s t+mass w s t)^2 ≤
      2*(mass v s t)^2+2*(mass w s t)^2 := by
    linarith [sq_nonneg (mass v s t-mass w s t)]
  apply (sum_le_sum (fun t _ => h t)).trans
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith [mass_sq_sum_le v s he,mass_sq_sum_le w s he']

def twoCuts (v w : ι → H) (s t : Finset ι) :=
  productRatio (maskedSum v t) (maskedSum v (s \ t))
    (maskedSum w t) (maskedSum w (s \ t))

private theorem twoCuts_identity (v w : ι → H) (s : Finset ι) :
    (2:ℝ)^s.card * |discrepancy v s-discrepancy w s| ≤
      4 * ∑ t ∈ s.powerset, twoCuts v w s t * (mass v s t + mass w s t) := by
  rw [← abs_of_nonneg (show 0 ≤ (2:ℝ)^s.card by positivity),← abs_mul,mul_sub,
    fairCut_scaled,fairCut_scaled,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [cutSum,cutSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun t _ => (productRatio_eq _ _ _ _).le

private theorem twoCuts_bound (v w : ι → H) (s : Finset ι) {q : ℝ} (hq : 0 ≤ q)
    (h : ∑ t ∈ s.powerset, twoCuts v w s t ^ 2 ≤ (2:ℝ)^s.card * q^2) :
    |discrepancy v s-discrepancy w s| ≤ 8*q*max (total v s) (total w s) := by
  let e := max (total v s) (total w s)
  have he : 0 ≤ e := (total_nonneg _ _).trans (le_max_left _ _)
  have hm := pair_mass v w s e (le_max_left _ _) (le_max_right _ _)
  have hh := (sum_mul_sq_le_sq_mul_sq s.powerset (twoCuts v w s)
    (fun t => mass v s t+mass w s t)).trans
    (mul_le_mul h hm (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h0 := pow_le_pow_left₀ (by positivity) (twoCuts_identity v w s) 2
  let N := (2:ℝ)^s.card
  have hn : 0 < N := by unfold N; positivity
  have hx : (N*|discrepancy v s-discrepancy w s|)^2 ≤ (N*(8*q*e))^2 := by
    unfold N
    linarith
  apply le_of_mul_le_mul_left _ hn
  change _ ≤ N*(8*q*e)
  nlinarith [show 0 ≤ N*(8*q*e) by positivity]

/-- The same scalar test summed over all cuts can be used for every
pair in the set. No factor involving the cardinality of the set occurs. -/
theorem twoCuts_imp (v w : ι → H) (s : Finset ι) {L W D u : ℝ}
    (hl : 0 < L) (hw : 0 ≤ W) (hd : 0 < D) (hu : 0 ≤ u)
    (b : Finset ι → ℝ)
    (h : ∀ t ∈ s.powerset, testExp L W D (twoCuts v w s t) ≤ b t)
    (ht : ∑ t ∈ s.powerset, b t ≤ s.powerset.card * Real.exp (u^2)) :
    |discrepancy v s-discrepancy w s| ≤
      8*(L*(W+D*u))*max (total v s) (total w s) := by
  apply twoCuts_bound v w s (by positivity)
  have hh := sum_testExp hl hw hd hu _ h ht
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

/-- The exact obstruction to increments of the signed error, in an
orientation that avoids a small denominator. -/
theorem dilation_identity (a d a' d' : ℝ) (hs : 0 < a+d) :
    (a-d)-(a'-d') =
      ((a^2-d^2)-(a'^2-d'^2))/(a+d) - (a'-d')*((a+d)-(a'+d'))/(a+d) := by
  field_simp
  ring

end HD001
