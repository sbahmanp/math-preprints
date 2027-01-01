import Keep

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

/-- The fourth balance in physical coordinates. -/
def last (p : Point) :=
  p 1*p 3+2*p 4*p 5*p 6*p 7-p 7*(p 0*p 5+p 1*p 4)-p 5*(p 2*p 7+p 3*p 6)

def factor (p : Point) := p 5*p 7*(p 7+p 3)
def drift (p : Point) (q v : ℝ) :=
  (p 0*p 5+(1+p 4)*p 1)*
  (p 1*(p 2*q-p 6*v)+p 5*(p 7+p 3)*(q*p 7+p 3*v-2*p 4*v*p 7))

variable {p : Point} {e q v : ℝ}

lemma factor_pos (hp : Upright p) : 0<factor p :=
  mul_pos (mul_pos hp.b hp.d) (add_pos hp.d hp.t)

/-- On every root the apparently singular quotient lo/e has this polynomial
numerator and a strictly positive denominator. No lower bound on e is needed. -/
lemma divided (hu : UnitPairs p) (he : last p=0) (hz : p 2=e*q) (hc : p 6=e*v) :
    factor p*lo p=e*drift p q v := by
  let d := p 1*(1-p 4)-p 0*p 5
  have h1 : p 5*lo p=(p 0*p 5+(1+p 4)*p 1)*d := by
    unfold d lo delta
    linear_combination p 1^2*hu.a
  have h2 : p 7*(p 7+p 3)*d=
      p 1*(p 2^2-p 6^2)+p 5*(p 7+p 3)*(p 2*p 7+p 3*p 6-2*p 4*p 6*p 7) := by
    unfold d
    unfold last at he
    linear_combination (p 7+p 3)*he+p 1*(hu.c-hu.w)
  rw [hz,hc] at h2
  unfold factor drift
  rw [hz,hc]
  linear_combination p 7*(p 7+p 3)*h1+(p 0*p 5+(1+p 4)*p 1)*h2

/-- Two simultaneous normalizations. The coordinates z,c have a common
scale e. The cross tests will use a second scale for z,a,c. -/
structure Transverse (p : Point) (q v : ℝ) : Prop extends Sector p where
  y : 0<p 1
  z : q≠0
  twice : q^2≠(2*v*p 7)^2
  forward : 0<drift p q v
  clear : drift p q v^2≠(factor p*v)^2

theorem Transverse.free (t : Transverse p q v)
    (hu : UnitPairs p) (hr : last p=0)
    (hes : 0<e) (hz : p 2=e*q) (hc : p 6=e*v)
    (ha : 0<p 4) (hbig : |p 6|<4*p 0*p 1*p 4)
    (hx : Cross (p 2) (p 4) (p 5) (p 6) (p 7) (p 4*p 6)) : Free p := by
  have hw := factor_pos t.toUpright
  have hg := divided hu hr hz hc
  have hl : 0<lo p := by
    have hh : 0<factor p*lo p := hg.symm ▸ mul_pos hes t.forward
    exact pos_of_mul_pos_right hh hw.le
  have hs : 0<2*p 0*p 1*p 4 := mul_pos (mul_pos (mul_pos (by norm_num) t.x) t.y) ha
  have hd : 0<delta p := by
    apply pos_of_mul_pos_right (a:=p 5) _ t.b.le
    unfold lo at hl
    linarith only [hl,hs]
  have hh : |p 6|<hi p := by
    unfold hi
    unfold lo at hl
    linarith only [hl,hbig]
  refine ⟨t.toSector,hd.ne',?_,?_,?_,?_,hx⟩
  · intro h
    apply t.clear
    apply mul_left_cancel₀ (pow_ne_zero 2 hes.ne')
    rw [←mul_pow,←hg,mul_pow,h,hc]
    ring
  · exact (sq_lt_sq.mpr (hh.trans_le (le_abs_self _))).ne'
  · rw [hz]; exact mul_ne_zero hes.ne' t.z
  intro h
  apply t.twice
  apply mul_left_cancel₀ (pow_ne_zero 2 hes.ne')
  rw [hz,hc] at h
  linear_combination h

lemma allow_big {h r : ℝ} (hh : 0<h)
    (hl : |r*p 6|<4*p 0*p 1*p 4) :
    |rescale h r p 6|<4*rescale h r p 0*rescale h r p 1*rescale h r p 4 := by
  change |r*h*p 6|<4*p 0*p 1*(h*p 4)
  rw [show r*h*p 6=h*(r*p 6) by ring,abs_mul,abs_of_pos hh]
  linarith only [mul_lt_mul_of_pos_left hl hh]

end FHTransfer.Family
#print axioms FHTransfer.Family.factor_pos
#print axioms FHTransfer.Family.divided
#print axioms FHTransfer.Family.Transverse.free
#print axioms FHTransfer.Family.allow_big
