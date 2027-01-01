import QLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

abbrev Point := Space 8
structure UnitPairs (p : Point) : Prop where
  x : p 0^2+p 1^2=1
  w : p 2^2+p 3^2=1
  a : p 4^2+p 5^2=1
  c : p 6^2+p 7^2=1

def gridA (p : Point) : Grid :=
  ((0,p 2,p 3),(p 0,p 4*p 6,p 4*p 7),(p 1,p 5*p 6,p 5*p 7))
def gridB (p : Point) : Grid :=
  ((0,p 2,-p 3),(p 0,p 4*p 6,-p 4*p 7),(-p 1,-p 5*p 6,p 5*p 7))
def gridD (_p : Point) : Grid :=
  ((1,0,0),(0,0,0),(0,0,0))
def energy (m n : ℝ) (p : Point) :=
  sqSum m n (gridA p) (gridB p) (gridD p)

lemma diagonal (m n : ℝ) {p : Point} (hp : UnitPairs p) :
    (energy m n p).1.1=2*m*n-1 := by
  simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD]
  linear_combination 2*(m-1)*hp.x+2*(n-1)*hp.w+2*((m-1)*(n-1))*((p 6^2+p 7^2)*hp.a+hp.c)

def rescale (h r : ℝ) (p : Point) : Point :=
  ![p 0,p 1,r*p 2,p 3,h*p 4,p 5,(r*h)*p 6,p 7]
end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.diagonal
