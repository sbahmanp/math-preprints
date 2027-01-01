import BranchLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

def disc (a : ℝ) := (1-a)^2+2*a*(1-a)*(2-a^2)
def shift (a : ℝ) := (Real.sqrt (disc a)-(1-a))/(2-a^2)
def balance (r x : ℝ) := x-r*shift (r*x)-
    Real.sqrt (1-x^2)*Real.sqrt (1-(r*shift (r*x))^2)

lemma denominator {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) : 0<2-a^2 := by
  nlinarith [ha.1,ha.2]

lemma geometry {a : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) :
    0≤shift a ∧ shift a<1 ∧
    (1-a^2)*(1-shift a^2)=(1-a+shift a)^2 := by
  have hg := denominator ha
  have hp := ha.1
  have hq := ha.2
  have hr : 0≤1-a := sub_nonneg.mpr hq
  have hd : (1-a)^2≤disc a := by
    unfold disc
    exact le_add_of_nonneg_right (by positivity)
  have hn : 0≤disc a := (sq_nonneg _).trans hd
  have hc : 1-a≤Real.sqrt (disc a) := by
    simpa only [Real.sqrt_sq hr] using Real.sqrt_le_sqrt hd
  have hj : 0≤shift a := div_nonneg (sub_nonneg.mpr hc) hg.le
  have he : (2-a^2)*shift a+(1-a)=Real.sqrt (disc a) := by
    rw [shift,mul_div_cancel₀ _ hg.ne',sub_add_cancel]
  have hs := congrArg (fun t : ℝ => t^2) he
  dsimp only at hs
  rw [Real.sq_sqrt hn,disc] at hs
  have hx : (2-a^2)*shift a^2+2*(1-a)*shift a=2*a*(1-a) := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination hs
  refine ⟨hj,?_,?_⟩
  · have h1 : 1≤2-a^2 := by nlinarith
    have h2 : 2*a*(1-a)≤1/2 := by nlinarith [sq_nonneg (2*a-1)]
    nlinarith only [hx,h2,mul_le_mul_of_nonneg_right h1 (sq_nonneg (shift a)),
      mul_nonneg hr hj,sq_nonneg (shift a-1)]
  · linear_combination -hx

lemma shift_cont : ContinuousOn shift (Set.Icc (0:ℝ) 1) := by
  have ha : Continuous (fun a => Real.sqrt (disc a)-(1-a)) := by unfold disc; fun_prop
  have hb : Continuous (fun a : ℝ => 2-a^2) := by fun_prop
  exact ha.continuousOn.div hb.continuousOn (fun _ h => (denominator h).ne')

lemma factor_bound {r x : ℝ} (hr : r∈Set.Icc (0:ℝ) 1) (hx : x∈Set.Icc (0:ℝ) 1) :
    r*x∈Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hr.1 hx.1,(mul_le_of_le_one_left hx.1 hr.2).trans hx.2⟩

lemma interior {r : ℝ} (hr : r∈Set.Icc (0:ℝ) 1) :
    ∃ x∈Set.Ioo (0:ℝ) 1, balance r x=0 := by
  have hc : ContinuousOn (fun x => shift (r*x)) (Set.Icc (0:ℝ) 1) :=
    shift_cont.comp (by fun_prop) (fun _ hx => factor_bound hr hx)
  have hf : ContinuousOn (balance r) (Set.Icc (0:ℝ) 1) := by
    unfold balance
    fun_prop
  have h₀ : balance r 0<0 := by simp [balance,shift,disc]
  have h₁ : 0<balance r 1 := by
    obtain ⟨hp,hq,_⟩ := geometry hr
    have hl := (mul_le_of_le_one_left hp hr.2).trans_lt hq
    simpa [balance] using hl
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hf
    (show (0:ℝ)∈Set.Icc _ _ from ⟨h₀.le,h₁.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩ <;>
    intro h <;> subst x <;> linarith

end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.geometry
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.interior
