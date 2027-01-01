import SPair

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def wrap (x : Site G) : G ⊕ G := if x.2 then .inr x.1 else .inl x.1

def ExactGram (u v : G → ℂ) (B : Site G → Site G → ℂ) := ∀ x y,
  ip (synth u v (wrap x)) (synth u v (wrap y)) =
    (if x=y then 1 else 0)+(scale G:ℂ)⁻¹ * B x y

def mate (A : G → ℂ) (x : G) := conj (A x)+I*delta G x

lemma exact_gram {A u v : G → ℂ} (ha : reflected A=A) (h0 : A 0=0)
    (h : Gram A (mate A) u v) : ExactGram u v (sheet A) := by
  have first (x y : G) :
      ip (synth u v (.inl x)) (synth u v (.inr y)) =
        (scale G:ℂ)⁻¹ * (if x=y then I else conj (A (x-y))) := by
    change ip (fun i => u (i-x)) (fun i => v (i-y))=_
    rw [ip_shift,h.ab,Pi.smul_apply,smul_eq_mul]
    by_cases he : x=y
    · subst y; simp [mate,delta,h0]
    simp [mate,delta,sub_eq_zero,he]
  rintro ⟨x,_|_⟩ ⟨y,_|_⟩
  · change ip (fun i => u (i-x)) (fun i => u (i-y))=_
    rw [ip_shift,h.aa]
    simp [sheet,delta,sub_eq_zero]
  · simp [wrap,sheet,first]
  · have hx : ip (synth u v (.inr x)) (synth u v (.inl y)) =
        conj (ip (synth u v (.inl y)) (synth u v (.inr x))) := by
      simp [ip,map_sum,mul_comm]
    rw [first] at hx
    change ip (synth u v (.inr x)) (synth u v (.inl y))=_
    rw [hx]
    have he : A (y-x)=conj (A (x-y)) := by rw [refl_entry ha,neg_sub]
    by_cases hxy : x=y
    · subst y; simp [sheet]
    simp [sheet,hxy,Ne.symm hxy,he]
  · change ip (fun i => v (i-x)) (fun i => v (i-y))=_
    rw [ip_shift,h.bb]
    simp [sheet,delta,sub_eq_zero]
    ring

def Unblocked (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] :=
  ∃ (u v : G → ℂ) (B : Site G → Site G → ℂ),
    ETF (synth u v) ∧ ExactGram u v B ∧ Primitive B

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.exact_gram
