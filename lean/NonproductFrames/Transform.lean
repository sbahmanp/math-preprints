import Convolution

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [Fintype G]

abbrev Freq (G : Type) [AddCommGroup G] := AddChar G ℂ

def ft (f : G → ℂ) (ψ : Freq G) := ∑ x,f x * ψ x
def ift (a : Freq G → ℂ) (x : G) := (Fintype.card G:ℂ)⁻¹ * ∑ ψ,a ψ * ψ (-x)

lemma ft_add (f g : G → ℂ) (ψ : Freq G) : ft (f+g) ψ=ft f ψ + ft g ψ := by
  simp [ft,add_mul,Finset.sum_add_distrib]
lemma ft_sub (f g : G → ℂ) (ψ : Freq G) : ft (f-g) ψ=ft f ψ - ft g ψ := by
  simp [ft,sub_mul,Finset.sum_sub_distrib]
lemma ft_scale (c : ℂ) (f : G → ℂ) (ψ : Freq G) : ft (c • f) ψ=c*ft f ψ := by
  simp [ft,mul_assoc,Finset.mul_sum]
lemma ft_reflect (f : G → ℂ) (ψ : Freq G) : ft (reflected f) ψ=conj (ft f ψ) := by
  rw [ft,ft,map_sum]
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  simp [reflected,AddChar.map_neg_eq_conj]

lemma ft_prod (f g : G → ℂ) (ψ : Freq G) :
    ft (convolve f g) ψ=ft f ψ * ft g ψ := by
  simp only [ft,conv_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [←Finset.sum_mul,mul_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight y)
  intro x
  change f (x-y)*g y*ψ x=g y*ψ y*(f (x-y)*ψ (x-y))
  have h : ψ (x-y)*ψ y=ψ x := by rw [←AddChar.map_add_eq_mul,sub_add_cancel]
  linear_combination -f (x-y)*g y*h

lemma ft_ift (a : Freq G → ℂ) (ψ : Freq G) : ft (ift a) ψ=a ψ := by
  classical
  have hn : (Fintype.card G:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ft,ift,mul_assoc,← Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (χ : Freq G) : (∑ x,a χ * χ (-x) * ψ x)=
      a χ * (if χ=ψ then (Fintype.card G:ℂ) else 0) := by
    rw [show (if χ=ψ then (Fintype.card G:ℂ) else 0)=∑ x,(ψ-χ) x by
      simp only [AddChar.sum_eq_ite,sub_eq_zero,eq_comm]]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [AddChar.sub_apply]
    ring
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp

variable [DecidableEq G]

lemma ft_delta (ψ : Freq G) : ft (delta G) ψ=1 := by
  simp [ft,delta,AddChar.map_zero_eq_one]

lemma ift_ft (f : G → ℂ) : ift (ft f)=f := by
  have hn : (Fintype.card G:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  funext j
  simp only [ift,ft,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (x : G) : (∑ ψ : Freq G, f x*ψ x*ψ (-j))=
      f x * (if x=j then (Fintype.card G:ℂ) else 0) := by
    simp only [mul_assoc,←AddChar.map_add_eq_mul,←Finset.mul_sum,
      AddChar.sum_apply_eq_ite,←sub_eq_add_neg,sub_eq_zero]
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  field_simp

lemma ft_injective : Function.Injective (ft (G:=G)) :=
  Function.LeftInverse.injective (g:=ift) ift_ft

end FHTransfer
#print axioms FHTransfer.ft_prod
#print axioms FHTransfer.ft_ift
#print axioms FHTransfer.ift_ft
#print axioms FHTransfer.ft_injective
#print axioms FHTransfer.ft_add
#print axioms FHTransfer.ft_sub
#print axioms FHTransfer.ft_scale
#print axioms FHTransfer.ft_reflect
#print axioms FHTransfer.ft_delta
