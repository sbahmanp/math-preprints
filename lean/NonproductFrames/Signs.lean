import SignOrbit
import Relate

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 1000000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


def flipped (F : Type) [AddCommGroup F] : F ≃ F := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}

abbrev sig (K : Kernel F) (L : Kernel G) (p : Point) := sheet (tile K L (gridA p))

theorem left_flip (hk : alternating K.p) (L : Kernel G) (p : Point) :
    Congruent (sig K L p) (sig K L (invertLeft p)) := by
  have ht (i : F) (j : G) : tile K L (gridA p) (i,j)=tile K L (gridA (invertLeft p)) (-i,j) := by
    simp [tile,tensor,series,gridA,invertLeft,hk i,rest,FHTransfer.delta]
    all_goals ring
  apply relabel (Equiv.prodCongr (flipped F) (Equiv.refl G))
  rintro ⟨a,b⟩ ⟨c,d⟩
  change tile K L _ (a-c,b-d)=tile K L _ (-a- -c,b-d)
  rw [show -a- -c= -(a-c) by abel,ht]

theorem right_flip (K : Kernel F) (hl : alternating L.p) (p : Point) :
    Congruent (sig K L p) (sig K L (invertRight p)) := by
  have ht (i : F) (j : G) : tile K L (gridA p) (i,j)=tile K L (gridA (invertRight p)) (i,-j) := by
    simp [tile,tensor,series,gridA,invertRight,hl j,rest,FHTransfer.delta]
  apply relabel (Equiv.prodCongr (Equiv.refl F) (flipped G))
  rintro ⟨a,b⟩ ⟨c,d⟩
  change tile K L _ (a-c,b-d)=tile K L _ (a-c,-b- -d)
  rw [show -b- -d= -(b-d) by abel,ht]

theorem both_flip (K : Kernel F) (L : Kernel G) (p : Point) :
    Congruent (sig K L p) (sig K L (reverseBoth p)) := by
  have ht : gridA (reverseBoth p)=gridA p := by simp [reverseBoth,gridA]
  unfold sig
  rw [ht]
  exact Congruent.refl _

theorem outer_flip (K : Kernel F) (L : Kernel G) (p : Point) :
    Congruent (sig K L p) (sig K L (reverseOuter p)) := by
  have ht : tile K L (gridA (reverseOuter p))= -tile K L (gridA p) := by
    funext i
    simp [tile,tensor,series,gridA,reverseOuter]
    all_goals ring
  unfold sig
  rw [ht]
  exact reverse_sheet _

end FHTransfer.Branches
#print axioms FHTransfer.Branches.left_flip
#print axioms FHTransfer.Branches.right_flip
#print axioms FHTransfer.Branches.both_flip
#print axioms FHTransfer.Branches.outer_flip
