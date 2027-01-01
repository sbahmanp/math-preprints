import Physical

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 900000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side

def invertLeft (p : Point) : Point := ![p 0,-p 1,p 2,p 3,p 4,-p 5,p 6,p 7]
def invertRight (p : Point) : Point := ![p 0,p 1,p 2,-p 3,p 4,p 5,p 6,-p 7]
def reverseBoth (p : Point) : Point := ![p 0,p 1,p 2,p 3,-p 4,-p 5,-p 6,-p 7]
def reverseOuter (p : Point) : Point := ![-p 0,-p 1,-p 2,-p 3,-p 4,-p 5,p 6,p 7]

variable {m n : ℝ} {p : Point}

lemma Solution.apply_invertLeft (he : Solution m n p) : Solution m n (invertLeft p) := by
  have he' : balances m n (invertLeft p)=![balances m n p 0,balances m n p 1,balances m n p 2,-balances m n p 3] := by
    funext j
    fin_cases j <;> simp [balances,invertLeft]
    all_goals ring1
  refine ⟨?_,?_⟩
  · constructor
    · simpa [invertLeft] using he.1.x
    · simpa [invertLeft] using he.1.w
    · simpa [invertLeft] using he.1.a
    simpa [invertLeft] using he.1.c
  rw [he',he.2]
  funext i
  fin_cases i <;> simp

lemma Solution.apply_invertRight (he : Solution m n p) : Solution m n (invertRight p) := by
  have he' : balances m n (invertRight p)=![balances m n p 0,balances m n p 1,balances m n p 2,-balances m n p 3] := by
    funext j
    fin_cases j <;> simp [balances,invertRight]
    all_goals ring1
  refine ⟨?_,?_⟩
  · constructor
    · simpa [invertRight] using he.1.x
    · simpa [invertRight] using he.1.w
    · simpa [invertRight] using he.1.a
    simpa [invertRight] using he.1.c
  rw [he',he.2]
  funext i
  fin_cases i <;> simp

lemma Solution.apply_reverseBoth (he : Solution m n p) : Solution m n (reverseBoth p) := by
  have he' : balances m n (reverseBoth p)=balances m n p := by
    funext j
    fin_cases j <;> simp [balances,reverseBoth]
    all_goals first | ring1 | (left; ring1)
  refine ⟨?_,?_⟩
  · constructor
    · simpa [reverseBoth] using he.1.x
    · simpa [reverseBoth] using he.1.w
    · simpa [reverseBoth] using he.1.a
    simpa [reverseBoth] using he.1.c
  rw [he',he.2]

lemma Solution.apply_reverseOuter (he : Solution m n p) : Solution m n (reverseOuter p) := by
  have he' : balances m n (reverseOuter p)=balances m n p := by
    funext j
    fin_cases j <;> simp [balances,reverseOuter]
    all_goals first | ring1 | (left; ring1)
  refine ⟨?_,?_⟩
  · constructor
    · simpa [reverseOuter] using he.1.x
    · simpa [reverseOuter] using he.1.w
    · simpa [reverseOuter] using he.1.a
    simpa [reverseOuter] using he.1.c
  rw [he',he.2]

end FHTransfer.Branches
#print axioms FHTransfer.Branches.Solution.apply_invertLeft
#print axioms FHTransfer.Branches.Solution.apply_invertRight
#print axioms FHTransfer.Branches.Solution.apply_reverseBoth
#print axioms FHTransfer.Branches.Solution.apply_reverseOuter
