import Conference
import Mathlib.Data.Matrix.Block

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {T : Type} [Fintype T] [DecidableEq T]

def coupling (A C : Matrix T T ℂ) := fromBlocks A C Cᴴ (-A)

/-- Exact compatibility for an arbitrary off-diagonal block. -/
theorem coupling_square (A C : Matrix T T ℂ) (ha : Aᴴ=A) (r : ℂ) :
    coupling A C*coupling A C=r • (1:Matrix (T ⊕ T) (T ⊕ T) ℂ) ↔
    A*C=C*A ∧ Cᴴ*C=C*Cᴴ ∧ A*A+C*Cᴴ=r • (1:Matrix T T ℂ) := by
  rw [coupling,fromBlocks_multiply,←fromBlocks_one,fromBlocks_smul,fromBlocks_inj]
  simp only [smul_zero,mul_neg,neg_mul,neg_neg,←sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨h1,h2,_,h4⟩
    refine ⟨h2,?_,h1⟩
    rw [add_comm] at h4
    exact add_left_cancel (h4.trans h1.symm)
  rintro ⟨h1,h2,h3⟩
  have h4 := congrArg Matrix.conjTranspose h1
  rw [conjTranspose_mul,conjTranspose_mul,ha] at h4
  exact ⟨h3,h1,h4,by rw [h2,add_comm,h3]⟩

/-- Hermitian companion with imaginary unit on its diagonal. -/
theorem imaginary_coupling (A D : Matrix T T ℂ) (ha : Aᴴ=A) (hd : Dᴴ=D) (r : ℂ) :
    let C := D+I • (1:Matrix T T ℂ)
    coupling A C*coupling A C=(r+1) • (1:Matrix (T ⊕ T) (T ⊕ T) ℂ) ↔
    A*D=D*A ∧ A*A+D*D=r • (1:Matrix T T ℂ) := by
  dsimp only
  rw [coupling_square _ _ ha]
  let C := D+I • (1:Matrix T T ℂ)
  have had : Cᴴ=D-I • (1:Matrix T T ℂ) := by
    simp [C,hd,sub_eq_add_neg]
  have hl : C*Cᴴ=D*D+1 := by
    rw [had]
    dsimp only [C]
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,smul_add,smul_smul,I_mul_I,neg_smul,one_smul]
    abel
  have hr : Cᴴ*C=D*D+1 := by
    rw [had]
    dsimp only [C]
    simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,smul_sub,smul_smul,I_mul_I,neg_smul,one_smul]
    abel
  have he : A*C=C*A ↔ A*D=D*A := by
    simp [C,Matrix.add_mul,Matrix.mul_add]
  change (A*C=C*A ∧ Cᴴ*C=C*Cᴴ ∧ A*A+C*Cᴴ=(r+1) • (1:Matrix T T ℂ)) ↔ _
  rw [he,hr,hl,add_smul,one_smul,←add_assoc]
  simp

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.coupling_square
#print axioms FHTransfer.Obstruction.imaginary_coupling
