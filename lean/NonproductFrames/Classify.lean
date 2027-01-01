import Batch
import Exhaust
import Physical

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 700000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


/-- Every normalized solution of the four phase equations occurs once,
and all eight values of the switching invariant are distinct. -/
structure Classification (m n : ℕ) (p : Ind → Point) : Prop where
  good : ∀ j, Solution m n (p j) ∧ Standard (p j) ∧ Free (p j) ∧ Peak (p j)
  full : ∀ x, Solution m n x → Standard x → ∃ j, x=p j
  apart : Function.Injective (fun j => Family.delta (p j)^2)

lemma Classification.unique {m n : ℕ} {p : Ind → Point} (hc : Classification m n p)
    {x : Point} (hs : Solution m n x) (hx : Standard x) : ∃! j, x=p j := by
  obtain ⟨i,hi⟩ := hc.full x hs hx
  exact ⟨i,hi,fun j hj => hc.apart (congrArg (fun q => Family.delta q^2) (hj.symm.trans hi))⟩

lemma num_modes : Fintype.card Ind=8 := by simp [Ind]

theorem classify {m : ℕ} (hm : 11≤m) :
    ∃ N : ℕ, ∀ n : ℕ, N<n → ∃ p : Ind → Point, Classification m n p := by
  have mp : 0<m := by omega
  have u := height_pos mp
  have hh : Range (height m) := by
    have hl : (11:ℝ)≤m := by exact_mod_cast hm
    exact ⟨u,by nlinarith only [height_sq mp,mul_le_mul_of_nonneg_right hl (sq_nonneg (height m))]⟩
  obtain ⟨d,g,cg⟩ := curves hh
  obtain ⟨ε,he,hu⟩ := Metric.mem_nhds_iff.mp ((cg.eight hh).and (cg.exhaust hh))
  obtain ⟨N,hN⟩ := small_height (mul_pos u he)
  refine ⟨N,?_⟩
  intro n hn
  have np : 0<n := by omega
  have v := ratio_pos mp np
  have hw : height m*PairsLift.ratio m n=height n := by
    have hx : (height m*PairsLift.ratio m n)^2=height n^2 := by
      apply mul_left_cancel₀ (show (n:ℝ)≠0 by positivity)
      rw [mul_pow,mul_comm (height m^2),second_sq mp np,height_sq np]
    nlinarith only [hx,mul_pos u v,height_pos np]
  have hε : PairsLift.ratio m n∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos v,←mul_lt_mul_iff_right₀ u,hw]
    exact (le_abs_self _).trans_lt (hN n hn)
  obtain ⟨hg,hf⟩ := hu hε
  obtain ⟨hr,hi⟩ := hg v.ne'
  refine ⟨fun j => point (height m) g j (PairsLift.ratio m n),?_,?_,hi⟩
  · intro j
    obtain ⟨h1,h2⟩ := hr j
    obtain ⟨a,b⟩ := (normal_iff u v (height_sq mp) (second_sq mp np)).mp h1
    exact ⟨a,b,h2⟩
  intro x hx hs
  obtain ⟨q,rfl⟩ := rescale_onto u v x
  obtain ⟨j,hj⟩ := hf q ((normal_iff u v (height_sq mp) (second_sq mp np)).mpr ⟨hx,hs⟩)
  exact ⟨j,congrArg (rescale _ _) hj⟩

end FHTransfer.Branches
#print axioms FHTransfer.Branches.Classification.unique
#print axioms FHTransfer.Branches.num_modes
#print axioms FHTransfer.Branches.classify
