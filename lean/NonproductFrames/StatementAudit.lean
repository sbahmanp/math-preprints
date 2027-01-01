import Closed

open scoped Matrix ComplexConjugate
open Matrix
noncomputable section
namespace StatementAudit

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Independent statement of the output. The conclusion uses raw dimensions and entries.
    In particular the impossible shapes have no parity, Hadamard or diagonal-block restriction. -/
theorem matrix_and_switching :
    ∃ (u v : ZMod 497 → ℂ)
      (B : Matrix (ZMod 497 × Bool) (ZMod 497 × Bool) ℂ),
    let F : Matrix (ZMod 497) (ZMod 497 × Bool) ℂ :=
      Matrix.of fun i j => if j.2 then v (i-j.1) else u (i-j.1)
    Fintype.card (ZMod 497)=497 ∧ Fintype.card (ZMod 497 × Bool)=994 ∧
    (∀ j, (Fᴴ*F) j j=1) ∧
    (∀ j k, j≠k → ‖(Fᴴ*F) j k‖=1/Real.sqrt 993) ∧
    F*Fᴴ=(2:ℂ) • (1:Matrix (ZMod 497) (ZMod 497) ℂ) ∧
    Fᴴ*F=1+(Real.sqrt 993:ℂ)⁻¹ • B ∧
    Bᴴ=B ∧ (∀ j, B j j=0) ∧ (∀ j k, j≠k → ‖B j k‖=1) ∧
    B*B=(993:ℂ) • (1:Matrix (ZMod 497 × Bool) (ZMod 497 × Bool) ℂ) ∧
    ∀ (R C : Type) [Fintype R] [Fintype C] (e : ZMod 497 × Bool ≃ R × C)
      (s : R → R → ℂ) (H : C → C → ℂ) (a : ZMod 497 × Bool → ℂ),
      1<Fintype.card R → 1<Fintype.card C →
      (∀ i j, i≠j → ‖s i j‖=1) → (∀ x, ‖a x‖=1) →
      ∃ x z, (e x).1≠(e z).1 ∧
        B x z≠a x*s (e x).1 (e z).1*H (e x).2 (e z).2*conj (a z) := by
  obtain ⟨_,_,_,u,v,B,_,_,_,_,_,_,_,hf,hg,hc,ht,_,hs,dim,_,_⟩ :=
    FHTransfer.Obstruction.certified_994
  obtain ⟨_,card,_,scale⟩ := FHTransfer.Obstruction.counts
  let F : Matrix (ZMod 497) (ZMod 497 × Bool) ℂ :=
    Matrix.of fun i j => if j.2 then v (i-j.1) else u (i-j.1)
  have sy : F=FHTransfer.Obstruction.synthesis u v := by
    ext i j
    rcases j with ⟨_,_|_⟩ <;> rfl
  have gr : Fᴴ*F=1+(Real.sqrt 993:ℂ)⁻¹ • B := by
    rw [sy,←scale]
    exact FHTransfer.Obstruction.exact_matrix hg
  refine ⟨u,v,B,dim,card,?_,?_,?_,gr,?_,hc.diag,hc.unit,hs,?_⟩
  · intro j
    change (Fᴴ*F) j j=1
    rw [gr]
    simp [hc.diag]
  · intro j k h
    change ‖(Fᴴ*F) j k‖=_
    rw [gr,Matrix.add_apply,Matrix.one_apply_ne h,zero_add,Matrix.smul_apply,smul_eq_mul,
      norm_mul,hc.unit j k h,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),one_div]
  · change F*Fᴴ=_
    rw [sy]
    exact FHTransfer.Obstruction.operator hf
  · apply Matrix.ext
    intro i j
    exact hc.herm j i
  intro R C _ _ e s H a hR hC h1 h2
  by_contra! h
  exact ht R C e hR hC ⟨s,H,a,h1,h2,h⟩

end StatementAudit
#print axioms StatementAudit.matrix_and_switching
