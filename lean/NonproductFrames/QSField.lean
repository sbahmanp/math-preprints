import QSRaw

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

def ir (h r : ℝ) (p : Point) :=
  (1-2*(r*h)^2)*p 2^2-h^2*p 3^2+(1-h^2)*(((h*p 4)^2+p 5^2)*((1-2*(r*h)^2)*p 6^2-p 7^2)+2*((r*h)*p 6)*(p 0*(h*p 4)+p 1*p 5))

def ri (h r : ℝ) (p : Point) :=
  (1-2*h^2)*r^2*p 0^2-(r*h)^2*p 1^2+(1-(r*h)^2)*((((r*h)*p 6)^2+p 7^2)*((1-2*h^2)*p 4^2-p 5^2)+2*(h*p 4)*(r*p 2*((r*h)*p 6)+p 3*p 7))

def rr (h r : ℝ) (p : Point) :=
  2*p 0*r*p 2+((1-2*h^2)*p 4^2-p 5^2)*((1-2*(r*h)^2)*p 6^2-p 7^2)+2*(r*p 6*(1-2*h^2)*p 0*p 4-((r*h)*p 6)*p 1*p 5)+2*(p 4*(1-2*(r*h)^2)*p 2*p 6-(h*p 4)*p 3*p 7)

def pp (h r : ℝ) (p : Point) :=
  p 1*p 3+2*(h*p 4)*p 5*((r*h)*p 6)*p 7-p 7*(p 0*p 5+p 1*(h*p 4))-p 5*(r*p 2*p 7+p 3*((r*h)*p 6))

def system (h r : ℝ) (p : Point) : Point :=
  ![(p 0)^2+p 1^2-1,
    (r*p 2)^2+p 3^2-1,
    (h*p 4)^2+p 5^2-1,
    ((r*h)*p 6)^2+p 7^2-1,
    ir h r p,
    ri h r p,
    rr h r p,
    pp h r p]

lemma circles {h r : ℝ} {p : Point} (he : system h r p=0) :
    UnitPairs (rescale h r p) := by
  constructor
  · exact sub_eq_zero.mp (show (p 0)^2+p 1^2-1=0 from congrFun he 0)
  · exact sub_eq_zero.mp (show (r*p 2)^2+p 3^2-1=0 from congrFun he 1)
  · exact sub_eq_zero.mp (show (h*p 4)^2+p 5^2-1=0 from congrFun he 2)
  · exact sub_eq_zero.mp (show ((r*h)*p 6)^2+p 7^2-1=0 from congrFun he 3)

end Skew

end FHTransfer.Bridge.Deform.PairsLift
