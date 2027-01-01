import Relate
import Peak

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 650000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Family

variable {G H : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]
variable {A : G → ℂ} {D : H → ℂ} {e : Site G ≃ Site H} {b : Bool}

def mirror {T : Type} (B : T → T → ℂ) (x y : T) := conj (B x y)

lemma Moves.mirrored (hc : Moves (sheet A) (mirror (sheet D)) e) :
    Tracks true A D e := by
  intro x y z
  rw [hc.triangle]
  simp [tri,Obstruction.ratio,mirror,tone]

lemma mirror_minus (hh : reflected A=A) :
    Congruent (-(sheet A)) (mirror (sheet A)) := by
  let ig : G ≃ G := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  let ib : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  have hf (x y : G) : conj (A (-x - -y))=A (x-y) := by
    rw [show -x - -y= -(x-y) by abel]
    exact congrFun hh (x-y)
  have hg (x y : G) : A (-x - -y)=conj (A (x-y)) := by
    rw [←hf x y,starRingEnd_self_apply]
  refine ⟨Equiv.prodCongr ig ib,fun x => if x.2 then -1 else 1,
    fun x => by dsimp;split <;> simp,?_⟩
  rintro ⟨i,s⟩ ⟨j,t⟩
  change -sheet A (i,s) (j,t)=(if s then -1 else 1)*conj (sheet A (-i,!s) (-j,!t))*
    conj (if t then -1 else 1)
  have hj : A (-i - -j)=conj (A (i-j)) := hg i j
  cases s <;> cases t <;> by_cases h : i=j <;>
    simp only [sheet,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte,neg_inj,hj] <;> simp [h]

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.Moves.mirrored
#print axioms FHTransfer.Recognition.mirror_minus
