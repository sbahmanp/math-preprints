import HD001.Weak

/-!
Finite mixtures and a posterior shift inequality. All mixing is deterministic.
An atom of weight one at zero is added outside the prior to keep the
denominator ≥ 1 on every input. A translated probability includes half
of that unnormalized mass.
-/

noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace

namespace HD001

inductive Prior (H : Type*) where
  | atom (b : H)
  | mix (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (p q : Prior H)

namespace Prior
variable {H Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def avg : Prior H → (H → ℝ) → ℝ
  | atom b, f => f b
  | mix t _ _ p q, f => t * p.avg f + (1-t) * q.avg f

theorem avg_mono (p : Prior H) {f g : H → ℝ} (h : ∀ b, f b ≤ g b) :
    p.avg f ≤ p.avg g := by
  induction p with
  | atom b => exact h b
  | mix t h0 h1 p q ip iq =>
    exact add_le_add (mul_le_mul_of_nonneg_left ip h0)
      (mul_le_mul_of_nonneg_left iq (sub_nonneg.mpr h1))

theorem avg_nonneg (p : Prior H) {f : H → ℝ} (h : ∀ b, 0 ≤ f b) :
    0 ≤ p.avg f := by
  induction p with
  | atom b => exact h b
  | mix t h0 h1 p q ip iq =>
    exact add_nonneg (mul_nonneg h0 ip) (mul_nonneg (sub_nonneg.mpr h1) iq)

theorem sq_avg_le (p : Prior H) (f : H → ℝ) :
    p.avg f ^ 2 ≤ p.avg (fun b => f b ^ 2) := by
  induction p with
  | atom b => exact le_rfl
  | mix t h0 h1 p q ip iq =>
    simp only [avg]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ip h0)
      (mul_le_mul_of_nonneg_left iq (sub_nonneg.mpr h1)))
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (p.avg f - q.avg f))]

theorem avg_bound (p : Prior H) {f : Ω → H → ℝ} {M : ℝ}
    (hf : ∀ b, Bound μ (fun ω => f ω b) M) :
    Bound μ (fun ω => p.avg (f ω)) M := by
  induction p with
  | atom b => exact hf b
  | mix t h0 h1 p q ip iq =>
    exact ((ip.mul h0).add (iq.mul (sub_nonneg.mpr h1))).mono (by linarith)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def kernel (z b : H) := Real.exp (⟪z,b⟫ - ‖b‖^2)

def F (p : Prior H) (z : H) : ℝ := 1 + p.avg (kernel z)

theorem F_ge (p : Prior H) (z : H) : 1 ≤ p.F z :=
  le_add_of_nonneg_right (p.avg_nonneg fun _ => (Real.exp_pos _).le)

theorem F_pos (p : Prior H) (z : H) : 0 < p.F z := zero_lt_one.trans_le (p.F_ge z)

theorem F_mix {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (p q : Prior H) (z : H) :
    (mix t h0 h1 q p).F z = t * q.F z + (1-t) * p.F z := by
  simp only [F,avg]
  ring

def shift : Prior H → H → Prior H
  | atom b, u => atom (b+u)
  | mix t h0 h1 p q, u => mix t h0 h1 (p.shift u) (q.shift u)

def candidate (p : Prior H) (u : H) : Prior H :=
  mix (1/2) (by norm_num) (by norm_num) (atom u) (p.shift u)

omit [InnerProductSpace ℝ H] in
theorem avg_shift (p : Prior H) (u : H) (f : H → ℝ) :
    (p.shift u).avg f = p.avg (fun b => f (b+u)) := by
  induction p <;> simp_all only [shift, avg]

def numerator : Prior H → H → H
  | atom b, z => kernel z b • b
  | mix t _ _ p q, z => t • p.numerator z + (1-t) • q.numerator z

def center (p : Prior H) (z : H) : H := (p.F z)⁻¹ • p.numerator z

theorem tangent (p : Prior H) (z v : H) (c a : ℝ) :
    Real.exp a * ((1+c-a) * p.avg (kernel z) + ⟪p.numerator z,v⟫) ≤
      p.avg (fun b => kernel z b * Real.exp (⟪b,v⟫ + c)) := by
  induction p with
  | atom b =>
    simp only [avg, numerator, real_inner_smul_left]
    calc
      _ = kernel z b * Real.exp a * ((⟪b,v⟫ + c - a) + 1) := by ring
      _ ≤ kernel z b * Real.exp a * Real.exp (⟪b,v⟫ + c - a) := by
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  | mix t h0 h1 p q ip iq =>
    simp only [avg,numerator,inner_add_left,real_inner_smul_left]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ip h0)
      (mul_le_mul_of_nonneg_left iq (sub_nonneg.mpr h1)))
    exact le_of_eq (by ring)

/-- Jensen's inequality for affine exponentials under the posterior.
The proof uses the tangent line of the exponential, including at the baseline atom. -/
theorem posterior (p : Prior H) (z v : H) (c : ℝ) :
    Real.exp (⟪p.center z,v⟫ + c) * p.F z ≤
      Real.exp c + p.avg (fun b => kernel z b * Real.exp (⟪b,v⟫ + c)) := by
  let a := ⟪p.center z,v⟫ + c
  have hb : Real.exp a * (1+c-a) ≤ Real.exp c := by
    calc
      _ = Real.exp a * ((c-a)+1) := by ring
      _ ≤ Real.exp a * Real.exp (c-a) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he : ⟪p.numerator z,v⟫ = (a - c) * p.F z := by
    dsimp [a,center]
    rw [add_sub_cancel_right, real_inner_smul_left]
    field_simp [(p.F_pos z).ne']
  apply le_trans _ (add_le_add hb (p.tangent z v c a))
  change Real.exp a * p.F z ≤ _
  rw [he]
  unfold F
  exact le_of_eq (by ring)

theorem shift_ineq (p : Prior H) (z u : H) :
    Real.exp (⟪z-(2:ℝ) • p.center z,u⟫ - ‖u‖^2) ≤
      2 * ((p.candidate u).F z / p.F z) := by
  have hk (b : H) : kernel z b * Real.exp (⟪b,(-2:ℝ) • u⟫ + (⟪z,u⟫ - ‖u‖^2)) =
      kernel z (b+u) := by
    rw [kernel,kernel,real_inner_smul_right,← Real.exp_add,inner_add_right,norm_add_sq_real]
    congr 1
    ring
  have ht := p.posterior z ((-2:ℝ) • u) (⟪z,u⟫ - ‖u‖^2)
  rw [real_inner_smul_right] at ht
  simp_rw [hk] at ht
  rw [inner_sub_left, real_inner_smul_left,
    show ⟪z,u⟫ - 2 * ⟪p.center z,u⟫ - ‖u‖^2 =
      -2 * ⟪p.center z,u⟫ + (⟪z,u⟫ - ‖u‖^2) by ring,
    ← mul_div_assoc, le_div_iff₀ (p.F_pos z)]
  apply ht.trans
  simp only [candidate,F,avg,avg_shift]
  change kernel z u + _ ≤ _
  linarith

theorem center_ineq (p : Prior H) (z : H) :
    Real.exp (‖p.center z‖^2 / 2) ≤
      1 + p.avg (fun b => Real.exp (2 * ⟪z,(1/2:ℝ) • b⟫ - ‖(1/2:ℝ) • b‖^2)) := by
  let u := p.center z
  have hc (b : H) :
      kernel z b * Real.exp (⟪b,u⟫ + (-(‖u‖^2)/2)) ≤
        Real.exp (2 * ⟪z,(1/2:ℝ) • b⟫ - ‖(1/2:ℝ) • b‖^2) := by
    rw [kernel, ← Real.exp_add, Real.exp_le_exp, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), real_inner_smul_right]
    nlinarith [norm_sub_sq_real b u, sq_nonneg ‖b-u‖, sq_nonneg ‖b‖]
  have ht := p.posterior z u (-(‖u‖^2)/2)
  change Real.exp (⟪u,u⟫ + _) * _ ≤ _ at ht
  rw [real_inner_self_eq_norm_sq, show ‖u‖^2 + -(‖u‖^2)/2 = ‖u‖^2/2 by ring] at ht
  apply le_trans (le_mul_of_one_le_right (Real.exp_pos _).le (p.F_ge z))
  exact ht.trans (add_le_add (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖u‖]))
    (p.avg_mono hc))

theorem center_continuous (p : Prior H) : Continuous p.center := by
  have hc (b : H) : Continuous fun z => kernel z b := by unfold kernel; fun_prop
  have ha : Continuous fun z => p.avg (kernel z) := by
    induction p with
    | atom b => exact hc b
    | mix t h0 h1 p q ip iq => exact (continuous_const.mul ip).add (continuous_const.mul iq)
  have hf : Continuous p.F := continuous_const.add ha
  have hb : Continuous p.numerator := by
    clear ha hf
    induction p with
    | atom b => exact (hc b).smul continuous_const
    | mix t h0 h1 p q ip iq => exact (continuous_const.smul ip).add (continuous_const.smul iq)
  exact (hf.inv₀ (fun z => (p.F_pos z).ne')).smul hb

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem kernel_meas (b : H) : Measurable fun z => kernel z b := by unfold kernel; fun_prop

theorem avg_kernel_meas (p : Prior H) : Measurable fun z => p.avg (kernel z) := by
  induction p with
  | atom b => exact kernel_meas _
  | mix t h0 h1 p q ip iq => exact (measurable_const.mul ip).add (measurable_const.mul iq)

@[fun_prop] theorem F_meas (p : Prior H) : Measurable p.F :=
  measurable_const.add p.avg_kernel_meas

theorem numerator_meas (p : Prior H) : Measurable p.numerator := by
  induction p with
  | atom b => exact (kernel_meas _).smul measurable_const
  | mix t h0 h1 p q ip iq => exact (measurable_const.smul ip).add (measurable_const.smul iq)

@[fun_prop] theorem center_meas (p : Prior H) : Measurable p.center :=
  p.F_meas.inv.smul p.numerator_meas

end Prior
end HD001
