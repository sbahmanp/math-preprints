import JFixed

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n : ℕ}

inductive Formula (n : ℕ) where
  | affine : ℤ → Row n → Formula n
  | num : ℤ → Formula n
  | add : Formula n → Formula n → Formula n
  | sub : Formula n → Formula n → Formula n
  | mul : Formula n → Formula n → Formula n

namespace Formula

def eval : Formula n → Vec n → ℝ
  | affine a l, x => (a:ℝ)+action l x
  | num c, _ => c
  | add a b, x => a.eval x+b.eval x
  | sub a b, x => a.eval x-b.eval x
  | mul a b, x => a.eval x*b.eval x

def jet : Formula n → Jet n
  | affine a l => Jet.affine a l
  | num c => Jet.num c
  | add a b => a.jet.add b.jet
  | sub a b => a.jet.sub b.jet
  | mul a b => a.jet.mul b.jet

theorem bound (a : Formula n) : Bound a.eval a.jet := by
  induction a with
  | affine a l => exact Bound.affine a l
  | num c => exact Bound.num c
  | add a b ha hb => exact ha.add hb
  | sub a b ha hb => exact ha.sub hb
  | mul a b ha hb => exact ha.mul hb

theorem zero (F : Fin n → Formula n) {M : ℤ} (hM : 0<M)
    (hv : ∀ i, Valid M i (F i).jet) :
    ∃ x, ‖x‖≤1 ∧ ∀ i, (F i).eval x=0 :=
  validate (f:=fun x i => (F i).eval x) hM (fun i => (F i).bound) hv

end Formula

end FHTransfer.Validation
#print axioms FHTransfer.Validation.Formula.bound
#print axioms FHTransfer.Validation.Formula.zero
