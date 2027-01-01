import FieldKernels

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem named_field (h : Fintype.card F%4=3) : ∃ K : Kernel F, K.p=chi (F:=F) I ∧ alternating K.p := by
  have hc : ringChar F≠2 := by
    intro e
    have := FiniteField.even_card_of_char_two e
    omega
  have hh : quadraticChar F (-1)= -1 := by
    rw [quadraticChar_neg_one hc,ZMod.χ₄_nat_eq_if_mod_four]
    simp [h,show Fintype.card F%2=1 by omega]
  have hp : alternating (chi (F:=F) I) := by
    intro i
    rw [chi,chi,←neg_one_mul i,map_mul,hh]
    simp
  obtain ⟨K,hk⟩ := field_kernel (a:=I) (by simp) (by simp) hc (by
    funext i
    rw [reflected,hp i]
    simp [chi])
  exact ⟨K,hk,by rw [hk]; exact hp⟩

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.named_field
