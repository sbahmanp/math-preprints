import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
Finite exponential budgets. A budget has a pointwise value and a bounded
integral. Weighted averages join many budgets on the same space.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace

namespace HD001

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- Both parts matter because the totalized Bochner integral alone would
not exclude nonintegrable functions. -/
structure Bound (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  integ : Integrable f μ
  le : (∫ x, f x ∂μ) ≤ a

namespace Bound
variable {f g : Ω → ℝ} {a b : ℝ}

theorem mono (h : Bound μ f a) (hab : a ≤ b) : Bound μ f b :=
  ⟨h.integ, h.le.trans hab⟩

theorem subfn (h : Bound μ g a) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hfg : ∀ x, f x ≤ g x) : Bound μ f a := by
  have hi : Integrable f μ := h.integ.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hfg x)
  exact ⟨hi, (integral_mono hi h.integ hfg).trans h.le⟩

theorem add (hf : Bound μ f a) (hg : Bound μ g b) :
    Bound μ (fun x => f x + g x) (a + b) := by
  refine ⟨hf.integ.add hg.integ, ?_⟩
  rw [integral_add hf.integ hg.integ]
  exact add_le_add hf.le hg.le

theorem mul (hf : Bound μ f a) {c : ℝ} (hc : 0 ≤ c) :
    Bound μ (fun x => c * f x) (c * a) := by
  refine ⟨hf.integ.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le hc

theorem const (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) :
    Bound μ (fun _ => a) a := ⟨integrable_const _, by simp⟩

theorem prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ω' → ℝ} (hF : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (hg : Bound μ g a) (h : ∀ x, Bound ν (fun y => F (x,y)) (g x)) :
    Bound (μ.prod ν) F a := by
  have hm : Measurable fun x => ∫ y, F (x,y) ∂ν :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have hb := hg.subfn hm (fun x => integral_nonneg fun y => hn (x,y)) fun x => (h x).le
  have hi : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (h x).integ, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hb.integ
  exact ⟨hi, by rw [integral_prod _ hi]; exact hb.le⟩

theorem prodLeft [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ω' → ℝ} (hF : Measurable F) (hn : ∀ p, 0 ≤ F p)
    (h : ∀ y, Bound μ (fun x => F (x,y)) a) : Bound (μ.prod ν) F a := by
  have hh : Bound (ν.prod μ) (fun p => F p.swap) a :=
    Bound.prod (hF.comp measurable_swap) (fun p => hn p.swap) (const ν a) h
  refine ⟨?_, ?_⟩
  · exact hh.integ.swap
  · simpa only [integral_prod_swap] using hh.le

end Bound

/-- The stochastic part of a chaining estimate. We work with the raw
exponential because arithmetic mixtures preserve its expectation. -/
structure Budget (μ : Measure Ω) where
  raw : Ω → ℝ
  one : ∀ ω, 1 ≤ raw ω
  meas : Measurable raw
  avg : Bound μ raw 64

namespace Budget

def cost (b : Budget μ) (ω : Ω) : ℝ := √(Real.log (b.raw ω))

theorem pos (b : Budget μ) (ω : Ω) : 0 < b.raw ω := lt_of_lt_of_le zero_lt_one (b.one ω)

theorem nonneg (b : Budget μ) (ω : Ω) : 0 ≤ b.cost ω := Real.sqrt_nonneg _

theorem cost_sq (b : Budget μ) (ω : Ω) :
    b.cost ω ^ 2 = Real.log (b.raw ω) := Real.sq_sqrt (Real.log_nonneg (b.one ω))

theorem exp_cost_sq (b : Budget μ) (ω : Ω) :
    Real.exp (b.cost ω ^ 2) = b.raw ω := by rw [cost_sq, Real.exp_log (b.pos ω)]

theorem cost_sq_le (b : Budget μ) (ω : Ω) : b.cost ω ^ 2 ≤ b.raw ω := by
  rw [cost_sq]
  exact Real.log_le_self (b.pos ω).le

theorem cost_meas (b : Budget μ) : Measurable b.cost := b.meas.log.sqrt

def basic (μ : Measure Ω) [IsProbabilityMeasure μ] : Budget μ :=
  ⟨fun _ => 1, fun _ => le_rfl, measurable_const, (Bound.const _ _).mono (by norm_num)⟩

theorem cost_le (b a : Budget μ) (ω : Ω) {d : ℝ} (hd : 0 ≤ d)
    (h : b.raw ω ≤ Real.exp (d ^ 2) * a.raw ω) : b.cost ω ≤ a.cost ω + d := by
  have hlog := Real.log_le_log (b.pos ω) h
  rw [Real.log_mul (Real.exp_pos _).ne' (a.pos ω).ne', Real.log_exp,
    ← a.cost_sq, ← b.cost_sq] at hlog
  nlinarith [b.nonneg ω, a.nonneg ω, mul_nonneg (a.nonneg ω) hd]

def mix (a b : Budget μ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Budget μ where
  raw ω := t * a.raw ω + (1-t) * b.raw ω
  one ω := by
    nlinarith [mul_le_mul_of_nonneg_left (a.one ω) h0,
      mul_le_mul_of_nonneg_left (b.one ω) (sub_nonneg.mpr h1)]
  meas := (measurable_const.mul a.meas).add (measurable_const.mul b.meas)
  avg := ((a.avg.mul h0).add (b.avg.mul (sub_nonneg.mpr h1))).mono (by linarith)

def pair (a b : Budget μ) : Budget μ := mix a b (1/2) (by norm_num) (by norm_num)

theorem pair_cost (a b : Budget μ) (ω : Ω) :
    a.cost ω ≤ (pair a b).cost ω + 1 ∧ b.cost ω ≤ (pair a b).cost ω + 1 := by
  have h : (2 : ℝ) ≤ Real.exp (1^2) := by
    norm_num; linarith [Real.add_one_le_exp 1]
  have hp := mul_le_mul_of_nonneg_right h ((pair a b).pos ω).le
  constructor <;> apply cost_le _ _ _ zero_le_one <;> apply le_trans _ hp <;>
    simp only [pair, mix] <;> linarith [a.pos ω, b.pos ω]

def left [IsProbabilityMeasure μ] (a : Budget μ) (ν : Measure Ω') [IsProbabilityMeasure ν] : Budget (μ.prod ν) where
  raw p := a.raw p.1
  one p := a.one p.1
  meas := a.meas.comp measurable_fst
  avg := ⟨a.avg.integ.comp_fst ν, by rw [integral_fun_fst]; simpa using a.avg.le⟩

def right [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Budget ν) : Budget (μ.prod ν) where
  raw p := a.raw p.2
  one p := a.one p.2
  meas := a.meas.comp measurable_snd
  avg := ⟨a.avg.integ.comp_snd μ, by rw [integral_fun_snd]; simpa using a.avg.le⟩

variable [IsProbabilityMeasure μ]

/-- Starting at k, give the ith term mass (k+1)/((i+1)(i+2)). -/
def pool (b : ℕ → Budget μ) : ℕ → ℕ → Budget μ
  | 0, _ => basic μ
  | n+1, k => mix (b k) (pool b n (k+1)) (1 / ((k : ℝ)+2))
      (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg (α := ℝ) k)])

theorem pool_raw (b : ℕ → Budget μ) (n k i : ℕ) (hk : k ≤ i) (hi : i < k+n) (ω : Ω) :
    ((k : ℝ)+1) * (b i).raw ω ≤ ((i : ℝ)+1)*((i : ℝ)+2) * (pool b n k).raw ω := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [pool]
    simp only [mix]
    have hden : 0 < (k : ℝ)+2 := by positivity
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hx := (pool b n k.succ).pos ω
      field_simp
      nlinarith [mul_nonneg (by positivity : 0 ≤ ((k : ℝ)+1)^2) hx.le,
        mul_nonneg (by positivity : 0 ≤ (k : ℝ)+1) hx.le]
    · have hprev := ih (k+1) (by omega) (by omega)
      push_cast at hprev
      have heq : (1:ℝ)-1/((k:ℝ)+2) = ((k:ℝ)+1)/((k:ℝ)+2) := by
        field_simp
        ring
      rw [heq]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 1/((k:ℝ)+2)) ((b k).pos ω).le))
        (by positivity : 0 ≤ ((i:ℝ)+1)*((i:ℝ)+2)))
      rw [← mul_assoc, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hden]
      convert mul_le_mul_of_nonneg_left hprev (by positivity : 0 ≤ (k:ℝ)+1) using 1 <;> ring

theorem pool_cost (b : ℕ → Budget μ) (n i : ℕ) (hi : i < n) (ω : Ω) :
    (b i).cost ω ≤ (pool b n 0).cost ω + 1 + 2 * √(Real.log ((i:ℝ)+1)) := by
  have h := pool_raw b n 0 i (Nat.zero_le _) (by omega) ω
  simp only [Nat.cast_zero, zero_add, one_mul] at h
  have h0 : 1 ≤ (i:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hlog := Real.log_nonneg h0
  rw [add_assoc]
  apply cost_le _ _ _ (by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ ((pool b n 0).pos ω).le
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity)]
  have h2 : Real.log ((i:ℝ)+2) ≤ Real.log 2 + Real.log ((i:ℝ)+1) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), Real.sq_sqrt hlog,
    Real.sqrt_nonneg (Real.log ((i:ℝ)+1))]

end Budget
end HD001
