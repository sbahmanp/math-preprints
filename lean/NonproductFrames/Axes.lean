import Angles

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Validation.Example

def bearing (T B A C : ℝ) : Fin 8 → ℝ :=
  ![T,-T,π/2-B,-(π/2-B),-(A+C),-(A-C),A-C,A+C]

variable {T B A C : ℝ}

lemma bearing_angle (i : Fin 8) : Angle T B A C (bearing T B A C i) := by
  fin_cases i <;> simp [Angle,SignPair,Offset,bearing]

lemma bearing_flip (i : Fin 8) :
    bearing T B A C (Validation.Example.flip i)= -bearing T B A C i := by
  fin_cases i <;> simp [Validation.Example.flip,bearing]

namespace Regular
variable (f : Regular T B A C)
include f

lemma first (j : Fin 8) (he : Real.sin (T-bearing T B A C j)=0) : j=0 := by
  have h := f.high
  have h' := f.span
  have l := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have ha := le_abs_self A
  have ha' := neg_le_abs A
  have hc := le_abs_self C
  have hc' := neg_le_abs C
  fin_cases j <;> norm_num [bearing] at he ⊢
  all_goals apply False.elim; refine off ?_ ?_ ?_ he <;> linarith


lemma second (j : Fin 8) (he : Real.sin (π/2-B-bearing T B A C j)=0) : j=2 := by
  have h := f.high
  have h' := f.span
  have l := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have ha := le_abs_self A
  have ha' := neg_le_abs A
  have hc := le_abs_self C
  have hc' := neg_le_abs C
  have he3 : Real.sin (π/2-B- -(π/2-B))≠0 := by
    rw [show π/2-B- -(π/2-B)= -2*B+π by ring,Real.sin_add_pi,ne_eq,neg_eq_zero]
    exact off (by linarith) (by linarith) (by intro z; apply f.z0; linarith)
  by_cases hj : j=3
  · subst j; exact False.elim (he3 he)
  clear he3
  fin_cases j <;> norm_num [bearing] at hj he ⊢ <;> first | rfl | exact False.elim (hj rfl) | skip
  all_goals apply False.elim; refine off ?_ ?_ ?_ he <;> linarith

lemma indices (i j : Fin 8) (hi : i.val<4)
    (he : Real.sin (bearing T B A C i-bearing T B A C j)=0) : i=j := by
  have hall : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hall with rfl|rfl|rfl|rfl
  · exact (f.first j he).symm
  · have e : Validation.Example.flip j=0 := by
      apply f.first
      rw [bearing_flip]
      change Real.sin (-T-bearing T B A C j)=0 at he
      rw [show T - -bearing T B A C j= -(-T-bearing T B A C j) by ring,Real.sin_neg,he,neg_zero]
    exact (show ∀ k : Fin 8, Validation.Example.flip k=0 → 1=k by decide) j e
  · exact (f.second j he).symm
  have e : Validation.Example.flip j=2 := by
    apply f.second
    rw [bearing_flip]
    change Real.sin (-(π/2-B)-bearing T B A C j)=0 at he
    rw [show π/2-B - -bearing T B A C j= -(-(π/2-B)-bearing T B A C j) by ring,Real.sin_neg,he,neg_zero]
  exact (show ∀ k : Fin 8, Validation.Example.flip k=2 → 3=k by decide) j e

end Regular

end FHTransfer.Family
#print axioms FHTransfer.Family.Regular.indices
