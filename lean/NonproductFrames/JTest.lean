import JData
import QSRaw

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Example
open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

set_option maxRecDepth 8000

lemma certificate (i : Fin 8) : Valid scale i (test i).jet := by
  fin_cases i <;> decide +kernel

lemma root : ∃ x, ‖x‖≤1 ∧ ∀ i, (test i).eval x=0 := Formula.zero test
  (show 0<scale by decide +kernel) certificate

def polynomial (p : Point) : Point :=
  let x := p 0
  let y := p 1
  let z := p 2
  let t := p 3
  let a := p 4
  let b := p 5
  let c := p 6
  let d := p 7
  let g := 5*a^2-b^2
  let h := 69*c^2-d^2
  ![x^2+y^2-1,z^2+t^2-1,a^2+b^2-1,c^2+d^2-1,
    69*z^2-t^2+6*((a^2+b^2)*h+2*c*(x*a+y*b)),
    5*x^2-y^2+70*((c^2+d^2)*g+2*a*(z*c+t*d)),
    2*x*z+g*h+2*c*(5*x*a-y*b)+2*a*(69*z*c-t*d),
    y*t+2*a*b*c*d-d*(x*b+y*a)-b*(z*d+t*c)]

lemma unit_pos : (0:ℝ)<unit := by norm_num [unit]

lemma homogeneity (x : Vec 8) (i : Fin 8) :
    (test i).eval x=(unit:ℝ)^4 * polynomial (point x) i := by
  have e (k : Fin 8) : (coord k).eval x=(unit:ℝ)*point x k := by
    unfold point
    rw [mul_div_cancel₀ _ unit_pos.ne']
  fin_cases i <;> simp [test,polynomial,Formula.eval,e] <;> ring

theorem in_box : ∃ x : Vec 8, ‖x‖≤1 ∧ polynomial (point x)=0 := by
  obtain ⟨x,hx,he⟩ := root
  refine ⟨x,hx,?_⟩
  funext i
  exact (mul_eq_zero.mp ((homogeneity x i).symm.trans (he i))).resolve_left
    (pow_ne_zero _ unit_pos.ne')

end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.certificate
#print axioms FHTransfer.Validation.Example.homogeneity
#print axioms FHTransfer.Validation.Example.in_box
#print axioms FHTransfer.Validation.Example.root
#print axioms FHTransfer.Validation.Example.unit_pos
