import BranchLocal
import QSField

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

lemma smooth :
    ContDiff ℝ 1 (fun a : Ambient 8 => system a.1.1 a.1.2 a.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simp [system]; fun_prop
  · simp [system]; fun_prop
  · simp [system]; fun_prop
  · simp [system]; fun_prop
  · simp [system,ir]; fun_prop
  · simp [system,ri]; fun_prop
  · simp [system,rr]; fun_prop
  · simp [system,pp]; fun_prop

end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.smooth
