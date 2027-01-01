import BranchLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

lemma fixed {n : ℕ} {p u : Space n} {i : Fin n} (h : p i=1)
    (e : HasDerivAt (fun s => path p u s i ^ 2 - 1) 0 0) : u i=0 := by
  have ht := e.unique (((from_path p u i).fun_pow 2).fun_sub (hasDerivAt_const (0:ℝ) 1))
  simpa [h] using ht.symm

lemma path_one {n : ℕ} {p u : Space n} {i : Fin n}
    (hp : p i=1) (hu : u i=0) (s : ℝ) : path p u s i=1 := by simp [path,hp,hu]

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.fixed
