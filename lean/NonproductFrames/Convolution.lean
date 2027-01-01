import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000

def delta (G : Type) [Zero G] [DecidableEq G] (x : G) : ℂ := if x=0 then 1 else 0
def rest (G : Type) [Zero G] [DecidableEq G] := (1:G → ℂ) - delta G
def tensor {F G : Type} (a : F → ℂ) (b : G → ℂ) (x : F × G) := a x.1 * b x.2

variable {G : Type} [AddCommGroup G] [Fintype G]

def convolve (f g : G → ℂ) (i : G) := ∑ y,f (i-y)*g y
def reflected (f : G → ℂ) (i : G) := conj (f (-i))
def corr (f : G → ℂ) := convolve f (reflected f)
def selfSquare (f : G → ℂ) := convolve f f
def quiet (f : G → ℂ) := ∀ i, f (-i)=f i
def alternating (f : G → ℂ) := ∀ i, f (-i)= -f i

lemma conv_sum (f g : G → ℂ) (i : G) : convolve f g i=∑ y,f (i-y)*g y := rfl

omit [Fintype G] in
lemma refl_entry {f : G → ℂ} (h : reflected f=f) (i : G) : conj (f i)=f (-i) := by
  simpa [reflected] using congrFun h (-i)

omit [Fintype G] in
lemma refl_add (f g : G → ℂ) : reflected (f+g)=reflected f+reflected g := by
  funext i; simp [reflected]

omit [Fintype G] in
lemma refl_smul (a : ℂ) (f : G → ℂ) : reflected (a • f)=conj a • reflected f := by
  funext i; simp [reflected]

lemma conv_flip (f g : G → ℂ) : convolve f g=convolve g f := by
  funext i
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro x
  simp [mul_comm]

lemma add_conv (a b c : G → ℂ) :
    convolve (a+b) c=convolve a c+convolve b c := by
  funext i; simp [convolve,add_mul,Finset.sum_add_distrib]

lemma conv_add (a b c : G → ℂ) :
    convolve a (b+c)=convolve a b+convolve a c := by
  funext i; simp [convolve,mul_add,Finset.sum_add_distrib]

lemma sub_conv (a b c : G → ℂ) :
    convolve (a-b) c=convolve a c-convolve b c := by
  funext i; simp [convolve,sub_mul,Finset.sum_sub_distrib]

lemma conv_sub (a b c : G → ℂ) :
    convolve a (b-c)=convolve a b-convolve a c := by
  funext i; simp [convolve,mul_sub,Finset.sum_sub_distrib]

lemma smul_conv (x : ℂ) (a b : G → ℂ) :
    convolve (x • a) b=x • convolve a b := by
  funext i; simp [convolve,mul_assoc,Finset.mul_sum]

lemma conv_smul (x : ℂ) (a b : G → ℂ) :
    convolve a (x • b)=x • convolve a b := by
  rw [conv_flip,smul_conv,conv_flip b]

lemma one_conv (a : G → ℂ) : convolve 1 a=(∑ i,a i) • (1:G → ℂ) := by
  funext i; simp [convolve]

variable [DecidableEq G]

omit [Fintype G] in
lemma refl_d : reflected (delta G)=delta G := by
  funext i; simp [reflected,delta]

omit [Fintype G] in
lemma refl_rest : reflected (rest G)=rest G := by
  funext i; simp [reflected,rest,delta]

lemma conv_d (a : G → ℂ) : convolve a (delta G)=a := by
  funext i; simp [convolve,delta]

lemma d_conv (a : G → ℂ) : convolve (delta G) a=a := by
  rw [conv_flip,conv_d]

lemma rest_conv_rest :
    convolve (rest G) (rest G)=((Fintype.card G:ℂ)-1) • delta G+
      ((Fintype.card G:ℂ)-2) • rest G := by
  rw [rest,sub_conv,conv_sub,one_conv,d_conv,conv_d]
  simp only [Pi.one_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  module

structure Kernel (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] where
  p : G → ℂ
  zero : p 0=0
  unit : ∀ x, x≠0 → ‖p x‖=1
  adj : reflected p=p
  total : ∑ x,p x=0
  square : convolve p p=(Fintype.card G:ℂ) • delta G - 1

namespace Kernel
variable (K : Kernel G)

lemma rest_core : convolve (rest G) K.p= -K.p := by
  rw [rest,sub_conv,one_conv,d_conv,K.total,zero_smul,zero_sub]

lemma conv_rest : convolve K.p (rest G)= -K.p := by rw [conv_flip,K.rest_core]

lemma square_alt : convolve K.p K.p=((Fintype.card G:ℂ)-1) • delta G-rest G := by
  rw [K.square,rest]
  module

end Kernel

section
variable {F : Type}
omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
lemma add_tensor (a : F → ℂ) (b c : G → ℂ) : tensor a (b+c)=tensor a b+tensor a c := by
  funext i; simp [tensor,mul_add]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
lemma tensor_add (a b : F → ℂ) (c : G → ℂ) : tensor (a+b) c=tensor a c+tensor b c := by
  funext i; simp [tensor,add_mul]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
lemma tensor_smul (x : ℂ) (a : F → ℂ) (b : G → ℂ) :
    tensor (x • a) b=x • tensor a b := by
  funext i; simp [tensor,mul_assoc]
end

end FHTransfer
#print axioms FHTransfer.conv_flip
#print axioms FHTransfer.Kernel.square_alt
#print axioms FHTransfer.conv_sum
#print axioms FHTransfer.refl_entry
#print axioms FHTransfer.refl_add
#print axioms FHTransfer.refl_smul
#print axioms FHTransfer.add_conv
#print axioms FHTransfer.conv_add
#print axioms FHTransfer.sub_conv
#print axioms FHTransfer.conv_sub
#print axioms FHTransfer.smul_conv
#print axioms FHTransfer.conv_smul
#print axioms FHTransfer.one_conv
#print axioms FHTransfer.refl_d
#print axioms FHTransfer.refl_rest
#print axioms FHTransfer.conv_d
#print axioms FHTransfer.d_conv
#print axioms FHTransfer.rest_conv_rest
#print axioms FHTransfer.Kernel.rest_core
#print axioms FHTransfer.Kernel.conv_rest
#print axioms FHTransfer.add_tensor
#print axioms FHTransfer.tensor_add
#print axioms FHTransfer.tensor_smul
