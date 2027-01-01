import Convolution
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {C : Type} [Fintype C] [DecidableEq C]

lemma even_involution (X : Matrix C C ℂ) (hh : X*X=1) (ht : X.trace=0) :
    2 ∣ Fintype.card C := by
  let P : Matrix C C ℂ := (1/2:ℂ) • (1+X)
  have hp : P*P=P := by
    dsimp [P]
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,hh,
      Matrix.mul_one]
    module
  have hq : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin'=P.toLin'
    rw [← Matrix.toLin'_mul,hp]
  have he := ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hq).trace
  rw [Matrix.trace_toLin'_eq] at he
  have hf : (Fintype.card C:ℂ)=2*(Module.finrank ℂ (LinearMap.range P.toLin') : ℂ) := by
    rw [←he]
    conv_rhs => enter [2]; unfold P
    rw [Matrix.trace_smul,Matrix.trace_add,ht,Matrix.trace_one,smul_eq_mul]
    ring
  exact ⟨Module.finrank ℂ (LinearMap.range P.toLin'),by exact_mod_cast hf⟩

theorem even_signature (Y : Matrix C C ℂ) (hn : 1<Fintype.card C)
    (hz : ∀ i, Y i i=0) (hy : Y*Y=((Fintype.card C:ℂ)-1) • (1:Matrix C C ℂ)) :
    2 ∣ Fintype.card C := by
  let r := Real.sqrt ((Fintype.card C:ℝ)-1)
  have hr : 0<(Fintype.card C:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hn)
  have hq : (r:ℂ)^2=(Fintype.card C:ℂ)-1 := by
    rw [←ofReal_pow,show r^2=(Fintype.card C:ℝ)-1 from Real.sq_sqrt hr.le]
    push_cast
    rfl
  have hne : (r:ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  apply even_involution ((r:ℂ)⁻¹ • Y)
  · rw [Matrix.smul_mul,Matrix.mul_smul,hy,←hq,smul_smul,smul_smul]
    rw [show (r:ℂ)⁻¹*(r:ℂ)⁻¹*(r:ℂ)^2=1 by field_simp,one_smul]
  rw [Matrix.trace_smul,show Y.trace=0 from by simp [Matrix.trace,hz],smul_zero]

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.even_involution
#print axioms FHTransfer.Obstruction.even_signature
