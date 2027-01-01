import JStable
import SPair

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

open FHTransfer.Validation.Example
variable {G : Type} [AddCommGroup G] {A : G → ℂ} {v : Fin 8 → ℂ}
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] {b : P × Q ≃+ G}

def Painted (A : G → ℂ) (v : Fin 8 → ℂ) := ∀ u, u≠0 → ∃ i, A u=v i

def Stripe (A : G → ℂ) (v : Fin 8 → ℂ) (b : P × Q ≃+ G) :=
  ∃ D : Fin 8 → Prop, (∀ i : Fin 8, D i → i.val<4) ∧
  ∀ u, u≠0 → ∃ i, A u=v i ∧ (D i ↔ (b.symm u).2=0)

lemma Painted.clear (h : Painted A v) (hh : reflected A=A) (s : Separated v) :
    Clear A := by
  refine ⟨hh,?_,?_⟩
  · intro i hi
    obtain ⟨a,he⟩ := h i hi
    rw [he,s.unit]
  intro i j k hi hj hk
  obtain ⟨a,ha⟩ := h i hi
  obtain ⟨b,hb⟩ := h j hj
  obtain ⟨c,hc⟩ := h k hk
  rw [ha,hb,hc]
  exact s.triple _ _ _

lemma Stripe.thin (h : Stripe A v b) (hh : reflected A=A) (s : Separated v) :
    Thin A b := by
  obtain ⟨D,d,t⟩ := h
  have ax (a : P) (ha : a≠0) : ∃ i : Fin 8, A (b (a,0))=v i ∧ D i := by
    obtain ⟨i,he,hf⟩ := t _ (vec_ne (b:=b) ha)
    exact ⟨i,he,hf.mpr (by simp)⟩
  constructor
  · intro a ha u hu he
    obtain ⟨i,hi,hd⟩ := ax a ha
    obtain ⟨j,hj,ht⟩ := t u hu
    rw [hi,hj] at he
    have hij := s.minus i j (d i hd) he
    subst j
    let z := (b.symm u).1
    have hz : u=b (z,0) := by
      rw [←ht.mp hd]
      exact (b.apply_symm_apply u).symm
    refine ⟨z,?_,?_,hz⟩
    · intro e
      apply hu
      rw [hz,e,show ((0:P),(0:Q))=0 from rfl,map_zero]
    intro e
    have hy : u= -(b (a,0)) := by
      rw [hz,e,←map_neg]
      simp
    have hq := refl_entry hh (b (a,0))
    rw [←hy,hj,hi,s.closed] at hq
    have hv := s.minus i (flip i) (d i hd) (by rw [hq])
    exact (show ∀ i : Fin 8, i≠flip i by decide) i hv
  intro a ha u hu he
  obtain ⟨i,hi,hd⟩ := ax a ha
  obtain ⟨j,hj,_⟩ := t u hu
  rw [hi,hj] at he
  exact s.plus i j (d i hd) he

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Painted.clear
#print axioms FHTransfer.Obstruction.Stripe.thin
