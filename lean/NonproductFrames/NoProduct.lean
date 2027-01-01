import SPair
import Parity

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type}

/-- This allows any common off-diagonal template, including the inner Hadamard of
    Kronecker multiplication. Only the inner signature condition is retained. -/
def HasProduct (B : Site G → Site G → ℂ) : Prop :=
  ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C) (_ : DecidableEq C)
    (e : Site G ≃ R × C) (s : R → R → ℂ) (H : C → C → ℂ) (Y : Matrix C C ℂ)
    (a : Site G → ℂ), 1<Fintype.card R ∧ 1<Fintype.card C ∧
    (∀ i, Y i i=0) ∧ Y*Y=((Fintype.card C:ℂ)-1) • (1:Matrix C C ℂ) ∧
    (∀ i j, i≠j → ‖s i j‖=1) ∧ (∀ x, ‖a x‖=1) ∧
    ∀ x z, (e x).1 ≠ (e z).1 → B x z=a x*s (e x).1 (e z).1*H (e x).2 (e z).2*conj (a z)

theorem Primitive.excludes_product {B : Site G → Site G → ℂ} (hp : Primitive B) :
    ¬ HasProduct B := by
  rintro ⟨R,C,f,g,d,e,s,h,Y,a,hr,hc,hz,hy,h1,h2,h3⟩
  letI : Fintype R := f
  letI : Fintype C := g
  letI : DecidableEq C := d
  exact hp R C e ⟨hr,hc,Or.inr (even_signature Y hc hz hy),s,h,a,h1,h2,h3⟩

theorem Primitive.relabel {T : Type} {B : Site G → Site G → ℂ}
    (hp : Primitive B) (e : Site T ≃ Site G) :
    Primitive (fun x y => B (e x) (e y)) := by
  rintro R C _ _ f ⟨hr,hc,hk,s,h,a,h1,h2,h3⟩
  refine hp R C (e.symm.trans f) ⟨hr,hc,hk,s,h,a ∘ e.symm,h1,fun x => h2 _,?_⟩
  intro x z hx
  have ht := h3 (e.symm x) (e.symm z) hx
  rw [e.apply_symm_apply,e.apply_symm_apply] at ht
  exact ht

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Primitive.excludes_product
#print axioms FHTransfer.Obstruction.Primitive.relabel
