import JTest
import QSTiles
import Reindex

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Example
open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

lemma valid_pairs {p : Point} (hp : polynomial p = 0) : UnitPairs p := by
  constructor
  · exact sub_eq_zero.mp (show p 0^2+p 1^2-1=0 from congrFun hp 0)
  · exact sub_eq_zero.mp (show p 2^2+p 3^2-1=0 from congrFun hp 1)
  · exact sub_eq_zero.mp (show p 4^2+p 5^2-1=0 from congrFun hp 2)
  · exact sub_eq_zero.mp (show p 6^2+p 7^2-1=0 from congrFun hp 3)

lemma relation {p : Point} (hp : polynomial p=0) :
    energy 7 71 p=baseGrid (2*7*71-1) := by
  apply Prod.ext
  · apply Prod.ext
    · exact diagonal _ _ (valid_pairs hp)
    apply Prod.ext
    · have hi := congrFun hp 4
      simp [polynomial,energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid] at hi ⊢
      linear_combination hi
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
  apply Prod.ext
  · apply Prod.ext
    · have hi := congrFun hp 5
      simp [polynomial,energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid] at hi ⊢
      linear_combination hi
    apply Prod.ext
    · have hi := congrFun hp 6
      simp [polynomial,energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid] at hi ⊢
      linear_combination hi
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
  · apply Prod.ext
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
    apply Prod.ext
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
    · have hi := congrFun hp 7
      simp [polynomial,energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid] at hi ⊢
      linear_combination 2*hi

theorem witness : Generated (ZMod 497) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : Fact (Nat.Prime 71) := ⟨by decide⟩
  obtain ⟨x,_,h⟩ := in_box
  obtain ⟨K,hk⟩ := odd_field (F:=ZMod 7) (by rw [ZMod.card])
  obtain ⟨L,hl⟩ := odd_field (F:=ZMod 71) (by rw [ZMod.card])
  apply cyclic (m:=7) (n:=71) (by decide)
  apply realize K L hk hl (valid_pairs h)
  simpa only [ZMod.card,Nat.cast_ofNat] using relation h

end Example

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Example.relation
#print axioms FHTransfer.Validation.Example.witness
#print axioms FHTransfer.Validation.Example.valid_pairs
