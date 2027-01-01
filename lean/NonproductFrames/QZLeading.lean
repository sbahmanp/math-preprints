import QSField
import QFixed

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew.Side

def lead (h : ℝ) (p : Point) : Point :=
  ![(((p 0^2)+(p 1^2))-1),
    0,
    ((((h^2)*(p 4^2))+(p 5^2))-1),
    0,
    (((p 2^2)-(h^2))+(((1-(h^2))*(((h^2)*(p 4^2))+(p 5^2)))*((p 6^2)-1))),
    ((((1-(2*(h^2)))*(p 4^2))-(p 5^2))+((2*h)*p 4)),
    ((((((1-(2*(h^2)))*(p 4^2))-(p 5^2))*((p 6^2)-1))+(((2*p 4)*p 2)*p 6))-((2*h)*p 4)),
    ((p 1-(p 0*p 5))-((p 1*h)*p 4))]

def slope (h : ℝ) (p u : Point) : Point :=
  ![(((2*p 0*u 0)+(2*p 1*u 1))-0),
    0,
    ((((2*h*0)*(p 4^2)+(h^2)*(2*p 4*u 4))+(2*p 5*u 5))-0),
    0,
    (((2*p 2*u 2)-(2*h*0))+(((0-(2*h*0))*(((h^2)*(p 4^2))+(p 5^2))+(1-(h^2))*(((2*h*0)*(p 4^2)+(h^2)*(2*p 4*u 4))+(2*p 5*u 5)))*((p 6^2)-1)+((1-(h^2))*(((h^2)*(p 4^2))+(p 5^2)))*((2*p 6*u 6)-0))),
    ((((0-(0*(h^2)+2*(2*h*0)))*(p 4^2)+(1-(2*(h^2)))*(2*p 4*u 4))-(2*p 5*u 5))+((0*h+2*0)*p 4+(2*h)*u 4)),
    ((((((0-(0*(h^2)+2*(2*h*0)))*(p 4^2)+(1-(2*(h^2)))*(2*p 4*u 4))-(2*p 5*u 5))*((p 6^2)-1)+(((1-(2*(h^2)))*(p 4^2))-(p 5^2))*((2*p 6*u 6)-0))+(((0*p 4+2*u 4)*p 2+(2*p 4)*u 2)*p 6+((2*p 4)*p 2)*u 6))-((0*h+2*0)*p 4+(2*h)*u 4)),
    ((u 1-(u 0*p 5+p 0*u 5))-((u 1*h+p 1*0)*p 4+(p 1*h)*u 4))]

lemma at_limit (h : ℝ) {p : Point}
    (h3 : p 3=1) (h7 : p 7=1) :
    system h 0 p=lead h p := by
  funext i
  fin_cases i <;> simp [system,lead,ir,ri,rr,pp,h3,h7] <;> ring

lemma slope_deriv (h : ℝ) (p u : Point) :
    HasDerivAt (fun s => lead h (path p u s)) (slope h p u) 0 := by
  have hh := from_path p u
  have c (x : ℝ) := hasDerivAt_const (0:ℝ) x
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [lead,slope] using ((((hh 0).fun_pow 2).fun_add ((hh 1).fun_pow 2)).fun_sub (c 1))
  · exact c 0
  · simpa [lead,slope] using (((((c h).fun_pow 2).fun_mul ((hh 4).fun_pow 2)).fun_add ((hh 5).fun_pow 2)).fun_sub (c 1))
  · exact c 0
  · simpa [lead,slope] using ((((hh 2).fun_pow 2).fun_sub ((c h).fun_pow 2)).fun_add ((((c 1).fun_sub ((c h).fun_pow 2)).fun_mul ((((c h).fun_pow 2).fun_mul ((hh 4).fun_pow 2)).fun_add ((hh 5).fun_pow 2))).fun_mul (((hh 6).fun_pow 2).fun_sub (c 1))))
  · simpa [lead,slope] using (((((c 1).fun_sub ((c 2).fun_mul ((c h).fun_pow 2))).fun_mul ((hh 4).fun_pow 2)).fun_sub ((hh 5).fun_pow 2)).fun_add (((c 2).fun_mul (c h)).fun_mul (hh 4)))
  · simpa [lead,slope] using (((((((c 1).fun_sub ((c 2).fun_mul ((c h).fun_pow 2))).fun_mul ((hh 4).fun_pow 2)).fun_sub ((hh 5).fun_pow 2)).fun_mul (((hh 6).fun_pow 2).fun_sub (c 1))).fun_add ((((c 2).fun_mul (hh 4)).fun_mul (hh 2)).fun_mul (hh 6))).fun_sub (((c 2).fun_mul (c h)).fun_mul (hh 4)))
  · simpa [lead,slope] using (((hh 1).fun_sub ((hh 0).fun_mul (hh 5))).fun_sub (((hh 1).fun_mul (c h)).fun_mul (hh 4)))

lemma reduce_deriv (h : ℝ) {p u : Point}
    (h3 : p 3=1) (h7 : p 7=1)
    (hd : HasDerivAt (fun s => system h 0 (path p u s)) 0 0) :
    u 3=0 ∧ u 7=0 ∧ slope h p u=0 := by
  have e3 : u 3=0 := by
    apply fixed h3
    simpa [system] using hasDerivAt_pi.mp hd 1
  have e7 : u 7=0 := by
    apply fixed h7
    simpa [system] using hasDerivAt_pi.mp hd 3
  refine ⟨e3,e7,?_⟩
  have he (s : ℝ) : system h 0 (path p u s)=lead h (path p u s) :=
    at_limit h (path_one h3 e3 s) (path_one h7 e7 s)
  simp only [he] at hd
  exact (slope_deriv h p u).unique hd

end Skew.Side

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Side.at_limit
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Side.slope_deriv
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Side.reduce_deriv
