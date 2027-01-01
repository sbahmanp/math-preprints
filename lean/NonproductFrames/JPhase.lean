import JExact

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

def palette (p : Point) : Fin 8 → ℂ :=
  let x : ℂ := p 0 + I*p 1
  let z : ℂ := p 2 + I*p 3
  let a : ℂ := p 4 + I*p 5
  let c : ℂ := p 6 + I*p 7
  ![x,conj x,z,conj z,a*c,a*conj c,conj a*c,conj a*conj c]

lemma palette_unit {p : Point} (hp : UnitPairs p) (j : Fin 8) : ‖palette p j‖=1 := by
  have h1 := rotate_free hp.x
  have h2 := rotate_free hp.w
  have h3 := rotate_free hp.a
  have h4 := rotate_free hp.c
  fin_cases j <;> simp [palette,h1,h2,h3,h4,-map_add]

def flip : Fin 8 → Fin 8 := ![1,0,3,2,7,6,5,4]

lemma flip_val (p : Point) (i : Fin 8) : conj (palette p i)=palette p (flip i) := by
  fin_cases i <;> simp [flip,palette]

def realCenter : Row 8 := ![508031,508031,94244,94244,-926145,986268,986268,-926145]
def imagCenter : Row 8 := ![861339,-861339,995549,-995549,377168,-165153,165153,-377168]
def center (i : Fin 8) : ℂ := ⟨realCenter i,imagCenter i⟩

open Formula in
def raw : Fin 8 → Formula 8 × Formula 8 :=
  let x := mul (num unit) (coord 0)
  let y := mul (num unit) (coord 1)
  let z := mul (num unit) (coord 2)
  let t := mul (num unit) (coord 3)
  let ac := mul (coord 4) (coord 6)
  let bd := mul (coord 5) (coord 7)
  let ad := mul (coord 4) (coord 7)
  let bc := mul (coord 5) (coord 6)
  ![(x,y),(x,sub (num 0) y),(z,t),(z,sub (num 0) t),
    (sub ac bd,add ad bc),(add ac bd,sub bc ad),
    (add ac bd,sub ad bc),(sub ac bd,sub (num 0) (add ad bc))]

lemma raw_eq (x : Vec 8) (i : Fin 8) :
    ((raw i).1.eval x=(unit:ℝ)^2*(palette (point x) i).re) ∧
    ((raw i).2.eval x=(unit:ℝ)^2*(palette (point x) i).im) := by
  have e (k : Fin 8) : (coord k).eval x=(unit:ℝ)*point x k := by
    unfold point
    rw [mul_div_cancel₀ _ unit_pos.ne']
  fin_cases i <;> simp [raw,palette,Formula.eval,e] <;> constructor <;> ring

end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.palette_unit
#print axioms FHTransfer.Validation.Example.flip_val
#print axioms FHTransfer.Validation.Example.raw_eq
