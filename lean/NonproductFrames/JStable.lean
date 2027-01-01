import DEst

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

open Centers

lemma small_gaps : Gaps ⟨realCenter,imagCenter⟩ := by constructor <;> decide +kernel

lemma fits_497 {x : Vec 8} (hx : ‖x‖≤1) (hp : polynomial (point x)=0) :
    Fits ⟨realCenter,imagCenter⟩ (scaled (point x)) := by
  refine ⟨small_gaps,fun i => ?_,disk hx⟩
  simp only [scaled,norm_mul,palette_unit (valid_pairs hp) i,mul_one]
  norm_num

lemma separated {x : Vec 8} (hx : ‖x‖≤1) (hp : polynomial (point x)=0) :
    Separated (palette (point x)) := (fits_497 hx hp).separated (valid_pairs hp)

end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.small_gaps
#print axioms FHTransfer.Validation.Example.fits_497
#print axioms FHTransfer.Validation.Example.separated
