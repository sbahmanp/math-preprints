import SideClass

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 4000000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {h r : ℝ} {p : Point}

def boxsize (h : ℝ) := 4+h⁻¹
def closedBox (h : ℝ) :=
  Set.Icc (fun _ : Fin 8 => -boxsize h) (fun _ : Fin 8 => boxsize h)

lemma bounded_qv (hh : Range h) (hr : |r|<1)
    (hp : system h r p=0) : p 2^2<16 ∧ p 6^2<16 := by
  have hx : p 0^2+p 1^2=1 := (circles hp).x
  have hz : (r*p 2)^2+p 3^2=1 := (circles hp).w
  have ha : (h*p 4)^2+p 5^2=1 := (circles hp).a
  have hc : (r*h*p 6)^2+p 7^2=1 := (circles hp).c
  have hb : |p 0*(h*p 4)+p 1*p 5|≤1 := by
    rw [abs_le]
    constructor
    · nlinarith only [hx,ha,sq_nonneg (p 0+h*p 4),sq_nonneg (p 1+p 5)]
    nlinarith only [hx,ha,sq_nonneg (p 0-h*p 4),sq_nonneg (p 1-p 5)]
  have h1 : ((r*h)*p 6)*(p 0*(h*p 4)+p 1*p 5)≥ -1 := by
    have hv : |r*h*p 6|≤1 := by
      rw [abs_le]
      constructor <;> nlinarith only [hc,sq_nonneg (p 7)]
    have ht := mul_le_mul hv hb (abs_nonneg _) (show (0:ℝ)≤1 by norm_num)
    rw [←abs_mul,one_mul,abs_le] at ht
    exact ht.1
  have h2 : h^2<1/9 := by nlinarith only [hh.pos,hh.upper]
  have h3 : (r*h)^2<1/9 := by
    rw [mul_pow]
    have he := abs_lt.mp hr
    have ht : r^2<1 := by nlinarith only [he.1,he.2]
    nlinarith only [h2,mul_le_mul_of_nonneg_right ht.le (sq_nonneg h)]
  have h4 : 1/2<(1-h^2)*(1-2*(r*h)^2) := by
    nlinarith only [h2,h3,mul_nonneg (sq_nonneg h) (sq_nonneg (r*h))]
  have h5 : 1/2<1-2*(r*h)^2 := by linarith only [h3]
  have h6 : h^2*p 3^2≤1 := by
    have ht : p 3^2≤1 := by nlinarith only [hz,sq_nonneg (r*p 2)]
    nlinarith only [h2,mul_le_mul_of_nonneg_left ht (sq_nonneg h)]
  have h7 : (1-h^2)*( -p 7^2+2*((r*h)*p 6)*(p 0*(h*p 4)+p 1*p 5))≥ -3 := by
    have ht : p 7^2≤1 := by nlinarith only [hc,sq_nonneg (r*h*p 6)]
    have hv := mul_le_mul_of_nonneg_left (show (-3:ℝ)≤ -p 7^2+2*((r*h)*p 6)*(p 0*(h*p 4)+p 1*p 5)
      by linarith only [h1,ht]) (show 0≤1-h^2 by linarith only [h2])
    nlinarith only [hv,sq_nonneg h]
  have he : ir h r p=0 := congrFun hp 4
  unfold ir at he
  rw [ha] at he
  have hc1 := mul_le_mul_of_nonneg_right h4.le (sq_nonneg (p 6))
  have hc2 := mul_le_mul_of_nonneg_right h5.le (sq_nonneg (p 2))
  constructor <;> nlinarith only [he,h6,h7,hc1,hc2,sq_nonneg (p 2),sq_nonneg (p 6)]

lemma closed_bound (hh : Range h) (hr : |r|<1) (hp : Normal h r p) : p∈closedBox h := by
  have hb := bounded_qv hh hr hp.1
  have h0 := hh.pos
  have hx : p 0^2+p 1^2=1 := (circles hp.1).x
  have hz : (r*p 2)^2+p 3^2=1 := (circles hp.1).w
  have ha : (h*p 4)^2+p 5^2=1 := (circles hp.1).a
  have hc : (r*h*p 6)^2+p 7^2=1 := (circles hp.1).c
  have hu : |p 4|≤h⁻¹ := by
    rw [←one_div,le_div_iff₀ h0,mul_comm,←abs_of_pos h0,←abs_mul,abs_le]
    constructor <;> nlinarith only [ha,sq_nonneg (p 5)]
  have bound (x : ℝ) (hxx : x^2≤16) : |x|≤boxsize h := by
    have hs : |x|≤4 := by
      rw [abs_le]
      constructor <;> nlinarith only [hxx]
    exact hs.trans (le_add_of_nonneg_right (inv_pos.mpr h0).le)
  have ht (i : Fin 8) : |p i|≤boxsize h := by
    fin_cases i
    · exact bound (p 0) (by nlinarith only [hx,sq_nonneg (p 1)])
    · exact bound (p 1) (by nlinarith only [hx,sq_nonneg (p 0)])
    · exact bound (p 2) hb.1.le
    · exact bound (p 3) (by nlinarith only [hz,sq_nonneg (r*p 2)])
    · exact hu.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤4))
    · exact bound (p 5) (by nlinarith only [ha,sq_nonneg (h*p 4)])
    · exact bound (p 6) hb.2.le
    exact bound (p 7) (by nlinarith only [hc,sq_nonneg (r*h*p 6)])
  exact ⟨fun i => (abs_le.mp (ht i)).1,fun i => (abs_le.mp (ht i)).2⟩

end FHTransfer.Branches
#print axioms FHTransfer.Branches.bounded_qv
#print axioms FHTransfer.Branches.closed_bound
