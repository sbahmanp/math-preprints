import QSField
import QFixed

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

def lead (r : ℝ) (p : Point) : Point :=
  ![(((p 0^2)+(p 1^2))-1),
    ((((r^2)*(p 2^2))+(p 3^2))-1),
    0,
    0,
    (((p 2^2)+(p 6^2))-1),
    ((((r^2)*(p 0^2))+(p 4^2))-1),
    (((((((r*p 0)+p 2)+(p 4*p 6))^2)-(((r^2)*(p 0^2))+(p 4^2)))-((p 2^2)+(p 6^2)))+1),
    (((p 1*p 3)-p 0)-(r*p 2))]

def slope (r : ℝ) (p u : Point) : Point :=
  ![(((2*p 0*u 0)+(2*p 1*u 1))-0),
    ((((2*r*0)*(p 2^2)+(r^2)*(2*p 2*u 2))+(2*p 3*u 3))-0),
    0,
    0,
    (((2*p 2*u 2)+(2*p 6*u 6))-0),
    ((((2*r*0)*(p 0^2)+(r^2)*(2*p 0*u 0))+(2*p 4*u 4))-0),
    ((((2*(((r*p 0)+p 2)+(p 4*p 6))*(((0*p 0+r*u 0)+u 2)+(u 4*p 6+p 4*u 6)))-(((2*r*0)*(p 0^2)+(r^2)*(2*p 0*u 0))+(2*p 4*u 4)))-((2*p 2*u 2)+(2*p 6*u 6)))+0),
    (((u 1*p 3+p 1*u 3)-u 0)-(0*p 2+r*u 2))]

lemma at_limit (r : ℝ) {p : Point}
    (h5 : p 5=1) (h7 : p 7=1) :
    system 0 r p=lead r p := by
  funext i
  fin_cases i <;> simp [system,lead,ir,ri,rr,pp,h5,h7] <;> ring

lemma slope_deriv (r : ℝ) (p u : Point) :
    HasDerivAt (fun s => lead r (path p u s)) (slope r p u) 0 := by
  have h := from_path p u
  have c (x : ℝ) := hasDerivAt_const (0:ℝ) x
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [lead,slope] using ((((h 0).fun_pow 2).fun_add ((h 1).fun_pow 2)).fun_sub (c 1))
  · simpa [lead,slope] using (((((c r).fun_pow 2).fun_mul ((h 2).fun_pow 2)).fun_add ((h 3).fun_pow 2)).fun_sub (c 1))
  · exact c 0
  · exact c 0
  · simpa [lead,slope] using ((((h 2).fun_pow 2).fun_add ((h 6).fun_pow 2)).fun_sub (c 1))
  · simpa [lead,slope] using (((((c r).fun_pow 2).fun_mul ((h 0).fun_pow 2)).fun_add ((h 4).fun_pow 2)).fun_sub (c 1))
  · simpa [lead,slope] using ((((((((c r).fun_mul (h 0)).fun_add (h 2)).fun_add ((h 4).fun_mul (h 6))).fun_pow 2).fun_sub ((((c r).fun_pow 2).fun_mul ((h 0).fun_pow 2)).fun_add ((h 4).fun_pow 2))).fun_sub (((h 2).fun_pow 2).fun_add ((h 6).fun_pow 2))).fun_add (c 1))
  · simpa [lead,slope] using ((((h 1).fun_mul (h 3)).fun_sub (h 0)).fun_sub ((c r).fun_mul (h 2)))

lemma reduce_deriv (r : ℝ) {p u : Point}
    (h5 : p 5=1) (h7 : p 7=1)
    (hd : HasDerivAt (fun s => system 0 r (path p u s)) 0 0) :
    u 5=0 ∧ u 7=0 ∧ slope r p u=0 := by
  have e5 : u 5=0 := by
    apply fixed h5
    simpa [system] using hasDerivAt_pi.mp hd 2
  have e7 : u 7=0 := by
    apply fixed h7
    simpa [system] using hasDerivAt_pi.mp hd 3
  refine ⟨e5,e7,?_⟩
  have he (s : ℝ) : system 0 r (path p u s)=lead r (path p u s) :=
    at_limit r (path_one h5 e5 s) (path_one h7 e7 s)
  simp only [he] at hd
  exact (slope_deriv r p u).unique hd

end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.at_limit
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.slope_deriv
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.reduce_deriv
