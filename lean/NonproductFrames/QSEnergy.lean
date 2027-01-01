import QSUndo

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

theorem exact_energy {h r m n : ℝ} (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) {p : Point} (he : system h r p=0) :
    energy m n (rescale h r p)=baseGrid (2*m*n-1) := by
  have hu := circles he
  apply Prod.ext
  · apply Prod.ext
    · exact diagonal m n hu
    apply Prod.ext
    · have hx : ir h r p=0 := congrFun he 4
      rw [undo_ir hh hr hm hn] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by positivity)
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
  apply Prod.ext
  · apply Prod.ext
    · have hx : ri h r p=0 := congrFun he 5
      rw [undo_ri hh hr hm hn] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by positivity)
    apply Prod.ext
    · have hx : rr h r p=0 := congrFun he 6
      rw [undo_rr hh hr hm hn] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by positivity)
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
  · apply Prod.ext
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
    apply Prod.ext
    · simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,baseGrid]
      ring
    · have hx : pp h r p=0 := congrFun he 7
      rw [undo_pp hh hr hm hn] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by positivity)

end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.exact_energy
