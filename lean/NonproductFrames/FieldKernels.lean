import Convolution

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma chi_corr (h : ringChar F ≠ 2) (x : F) :
    (∑ t, quadraticChar F (x-t)*quadraticChar F (-t))=
      (if x=0 then (Fintype.card F:ℤ) else 0)-1 := by
  by_cases hx : x=0
  · subst x
    have he (t : F) :
        quadraticChar F (0-t)*quadraticChar F (-t)=1-(if t=0 then 1 else 0) := by
      by_cases ht : t=0
      · simp [ht]
      rw [zero_sub,←pow_two,quadraticChar_sq_one (neg_ne_zero.mpr ht),if_neg ht,sub_zero]
    simp only [he,Finset.sum_sub_distrib]
    simp
  let e : F ≃ F := (Equiv.inv F).trans ((Equiv.mulLeft₀ x hx).trans (Equiv.subLeft 1))
  have he (t : F) : quadraticChar F (x-t)*quadraticChar F (-t)=
      quadraticChar F (e t)-(if t=0 then 1 else 0) := by
    change _=quadraticChar F (1-x*t⁻¹)-_
    by_cases ht : t=0
    · simp [ht]
    have hh : x-t=(1-x*t⁻¹)*(-t) := by field_simp; ring
    rw [if_neg ht,sub_zero,hh,map_mul,mul_assoc,←pow_two,
      quadraticChar_sq_one (neg_ne_zero.mpr ht),mul_one]
  simp only [he,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp e (quadraticChar F),quadraticChar_sum_zero h]
  simp [hx]

def chi (a : ℂ) (x : F) := a*(quadraticChar F x:ℂ)

lemma field_kernel {a : ℂ} (ha : a*conj a=1) (hu : ‖a‖=1)
    (h : ringChar F≠2) (he : reflected (chi (F:=F) a)=chi a) :
    ∃ K : Kernel F, K.p=chi a := by
  refine ⟨⟨chi a,by simp [chi],?_,he,?_,?_⟩,rfl⟩
  · intro x hx
    rcases quadraticChar_dichotomy hx with hp|hp <;> simp [chi,hp,hu]
  · simp only [chi,←Finset.mul_sum,←Int.cast_sum,quadraticChar_sum_zero h,Int.cast_zero,mul_zero]
  · funext i
    have ht (t : F) : chi a (i-t)*chi a t=
        ((quadraticChar F (i-t)*quadraticChar F (-t):ℤ):ℂ) := by
      conv_lhs =>
        arg 2
        rw [←congrFun he t]
      simp only [reflected,chi,map_mul,map_intCast,Int.cast_mul]
      rw [mul_mul_mul_comm,ha,one_mul]
    simp only [conv_sum,ht,←Int.cast_sum,chi_corr h,delta,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Pi.one_apply]
    split <;> simp

lemma even_field (h : Fintype.card F%4=1) : ∃ K : Kernel F, quiet K.p := by
  have hc : ringChar F≠2 := by
    intro e
    have := FiniteField.even_card_of_char_two e
    omega
  have hh : quadraticChar F (-1)=1 := by
    rw [quadraticChar_neg_one hc,ZMod.χ₄_nat_eq_if_mod_four]
    simp [h,show Fintype.card F%2=1 by omega]
  have hp : quiet (chi (F:=F) 1) := by
    intro i
    rw [chi,chi,←neg_one_mul i,map_mul,hh]
    simp
  obtain ⟨K,hk⟩ := field_kernel (a:=1) (by simp) (by simp) hc (by
    funext i
    rw [reflected,hp i]
    simp [chi])
  exact ⟨K,by rw [hk]; exact hp⟩

lemma odd_field (h : Fintype.card F%4=3) : ∃ K : Kernel F, alternating K.p := by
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
  exact ⟨K,by rw [hk]; exact hp⟩

end FHTransfer
#print axioms FHTransfer.chi_corr
#print axioms FHTransfer.field_kernel
#print axioms FHTransfer.even_field
#print axioms FHTransfer.odd_field
