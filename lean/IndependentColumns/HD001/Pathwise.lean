import HD001.FairCut

/-!
Use the exact signed fair-cut identity before taking absolute values.
The denominator is normalized separately within each cut. All terms
use the same realization of the original columns.
-/

noncomputable section
open Finset Real
open scoped RealInnerProductSpace

namespace HD001

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A cut normalized by the two realized output norms. Division by zero
is totalized as zero, and the numerator then vanishes. -/
def cross (x y : H) : ℝ := |⟪x,y⟫| / (‖x‖+‖y‖)

theorem cross_nonneg (x y : H) : 0 ≤ cross x y := by unfold cross; positivity

theorem cross_identity (x y : H) : |⟪x,y⟫| = cross x y * (‖x‖+‖y‖) := by
  by_cases h : ‖x‖+‖y‖ = 0
  · have hx := norm_eq_zero.mp (show ‖x‖ = 0 by linarith [norm_nonneg x,norm_nonneg y])
    simp [hx,cross]
  exact (div_mul_cancel₀ _ h).symm

def mass (v : ι → H) (s t : Finset ι) : ℝ :=
  ‖maskedSum v t‖ + ‖maskedSum v (s \ t)‖

theorem mass_sq_sum (v : ι → H) (s : Finset ι) :
    (∑ t ∈ s.powerset, mass v s t ^ 2) ≤
      (2:ℝ)^s.card * (‖maskedSum v s‖^2 + realizedEnergy v s ^ 2) := by
  have he (t : Finset ι) (ht : t ∈ s.powerset) :
      mass v s t ^ 2 ≤ 2*‖maskedSum v s‖^2 -
        4*⟪maskedSum v t, maskedSum v (s \ t)⟫ := by
    have hs : maskedSum v t + maskedSum v (s \ t) = maskedSum v s := by
      rw [add_comm]
      exact Finset.sum_sdiff (mem_powerset.mp ht)
    rw [← hs,norm_add_sq_real,mass]
    linarith [sq_nonneg (‖maskedSum v t‖-‖maskedSum v (s \ t)‖)]
  apply (sum_le_sum he).trans
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.mul_sum, ← cutSum, ← fairCut_scaled,discrepancy,realizedEnergy_sq]
  exact le_of_eq (by ring)

private theorem cancel_mass {a d N B C M : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hn : 0 < N) (hb : 0 ≤ B) (h₁ : N*|a^2-d^2| ≤ 4*C)
    (h₂ : C^2 ≤ B*M) (hm : M ≤ N*(a^2+d^2)) :
    |a-d|^2 ≤ (16/N)*B := by
  rcases eq_or_lt_of_le (show 0 ≤ a+d by positivity) with hz | hz
  · rw [show a = d by linarith, sub_self, abs_zero]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  have he : |a^2-d^2| = |a-d| * (a+d) := by
    rw [show a^2-d^2 = (a-d)*(a+d) by ring,abs_mul,abs_of_pos hz]
  rw [he] at h₁
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ : M ≤ N*(a+d)^2 :=
    hm.trans (mul_le_mul_of_nonneg_left (by nlinarith) hn.le)
  have h₅ := h₂.trans (mul_le_mul_of_nonneg_left h₄ hb)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ (show 0 < N*(a+d)^2 by positivity)
  linarith

/-- The offset-free signed-cut estimate. -/
theorem realized_error_sq_le (v : ι → H) (s : Finset ι) (b : Finset ι → ℝ)
    (h : ∀ t ∈ s.powerset, cross (maskedSum v t) (maskedSum v (s \ t)) ≤ b t) :
    |‖maskedSum v s‖ - realizedEnergy v s|^2 ≤
      (16/(2:ℝ)^s.card) * ∑ t ∈ s.powerset, b t ^ 2 := by
  have hn : 0 < (2:ℝ)^s.card := by positivity
  apply cancel_mass (a := ‖maskedSum v s‖) (d := realizedEnergy v s)
    (B := ∑ t ∈ s.powerset, b t ^ 2) (C := ∑ t ∈ s.powerset, b t * mass v s t)
    (norm_nonneg _) (Real.sqrt_nonneg _) hn (sum_nonneg fun t _ => sq_nonneg (b t)) _
    (sum_mul_sq_le_sq_mul_sq _ b (mass v s)) (mass_sq_sum v s)
  rw [realizedEnergy_sq,← discrepancy]
  have hh := fairCut_abs_le v s
  rw [← mul_div_assoc,le_div_iff₀ hn,mul_comm |discrepancy v s|] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun t ht => ?_
  rw [cross_identity]
  exact mul_le_mul_of_nonneg_right (h t ht) (add_nonneg (norm_nonneg _) (norm_nonneg _))

end HD001
