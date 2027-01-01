import JPhase

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Example
open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open Complex

def inside (a : Formula 8) (c : ℤ) :=
  |1000000*a.jet.c-unit^2*c|+1000000*a.jet.b≤1000*unit^2

instance (a : Formula 8) (c : ℤ) : Decidable (inside a c) := by
  unfold inside
  infer_instance

lemma local_box (i : Fin 8) :
    inside (raw i).1 (realCenter i) ∧ inside (raw i).2 (imagCenter i) := by
  fin_cases i <;> decide +kernel

lemma close {x : Vec 8} (hx : ‖x‖≤1) {a : Formula 8} {c : ℤ} {y : ℝ}
    (h : inside a c) (hy : a.eval x=(unit:ℝ)^2*y) :
    |1000000*y-c|≤1000 := by
  have hd := a.bound.deviation x hx
  rw [hy] at hd
  have hh : |1000000*(a.jet.c:ℝ)-(unit:ℝ)^2*c|+1000000*a.jet.b≤1000*(unit:ℝ)^2 := by
    unfold inside at h
    exact_mod_cast h
  have hu := pow_pos unit_pos 2
  rw [← mul_le_mul_iff_right₀ hu,← abs_of_pos hu,← abs_mul]
  rw [abs_of_pos hu]
  rcases abs_le.mp hd with ⟨h1,h2⟩
  have h3 := le_abs_self (1000000*(a.jet.c:ℝ)-(unit:ℝ)^2*c)
  have h4 := neg_le_abs (1000000*(a.jet.c:ℝ)-(unit:ℝ)^2*c)
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,h3,h4,hh]

def scaled (p : Point) (i : Fin 8) := (1000000:ℂ)*palette p i

lemma disk {x : Vec 8} (hx : ‖x‖≤1) (i : Fin 8) :
    ‖scaled (point x) i-center i‖≤2000 := by
  obtain ⟨h1,h2⟩ := local_box i
  obtain ⟨h3,h4⟩ := raw_eq x i
  have h5 := close hx h1 h3
  have h6 := close hx h2 h4
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp [scaled,center]
  linarith

structure Separated (v : Fin 8 → ℂ) : Prop where
  unit : ∀ i, ‖v i‖=1
  closed : ∀ i, conj (v i)=v (flip i)
  triple : ∀ i j k, (v i*v j*v k).re≠0
  plus : ∀ i j : Fin 8, i.val<4 → v i*v i≠-(v j*v j)
  minus : ∀ i j : Fin 8, i.val<4 → v i*v i=v j*v j → i=j

end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.local_box
#print axioms FHTransfer.Validation.Example.close
#print axioms FHTransfer.Validation.Example.disk
