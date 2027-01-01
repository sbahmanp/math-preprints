import QSSeed
import QSSmooth

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew.Seed
variable {r : ℝ} (b : Seed r)

def A := b.y*b.t+b.x*b.t^2
def B := r*b.y*(b.t-b.y*r*b.j)
def C := r*b.u*b.v-r^2*b.x*b.v^2
def D := b.u*b.v+b.u^2*b.j

lemma positive : 0<b.D ∧ 0<b.A*b.D-b.B*b.C := by
  have hr := b.low
  have hl := b.high
  have hj := b.jp
  have hx := b.xp
  have hy := b.yp
  have ht := b.tp
  have hu := b.up
  have hv := b.vp
  have h₁ : r*b.j<b.x := by linarith only [b.cross,mul_pos hy ht]
  have h₂ : b.y<b.t := by
    nlinarith only [b.xunit,b.wunit,h₁,hy,ht,mul_nonneg hr hj]
  have hb : 0≤b.B := by
    have hq : b.y*r*b.j<b.t := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_right hy.le
        ((mul_le_of_le_one_left hj hl).trans b.jl.le)).trans_lt h₂
    unfold B
    exact mul_nonneg (mul_nonneg hr hy.le) (sub_nonneg.mpr hq.le)
  have hd : 0<b.D := by unfold D; positivity
  have he : 0<b.A-r*b.B := by
    have hp : 0≤1-r^2 := by nlinarith
    rw [show b.A-r*b.B=(1-r^2)*b.y*b.t+b.x*b.t^2+r^3*b.y^2*b.j by unfold A B; ring]
    positivity
  have hf : 0≤r*b.D-b.C := by
    rw [show r*b.D-b.C=r*b.u^2*b.j+r^2*b.x*b.v^2 by unfold C D; ring]
    positivity
  refine ⟨hd,?_⟩
  rw [show b.A*b.D-b.B*b.C=(b.A-r*b.B)*b.D+b.B*(r*b.D-b.C) by ring]
  exact add_pos_of_pos_of_nonneg (mul_pos he hd) (mul_nonneg hb hf)

lemma kernel {u : Point} (e5 : u 5=0) (e7 : u 7=0) (hs : slope r b.start u=0) : u=0 := by
  have h0 : (((2*b.x*u 0)+(2*b.y*u 1))-0)=0 :=
    congrFun hs 0
  have h1 : ((((2*r*0)*((-b.j)^2)+(r^2)*(2*(-b.j)*u 2))+(2*b.t*u 3))-0)=0 :=
    congrFun hs 1
  have h4 : (((2*(-b.j)*u 2)+(2*b.v*u 6))-0)=0 :=
    congrFun hs 4
  have h5 : ((((2*r*0)*(b.x^2)+(r^2)*(2*b.x*u 0))+(2*b.u*u 4))-0)=0 :=
    congrFun hs 5
  have h6 : ((((2*(((r*b.x)+(-b.j))+(b.u*b.v))*(((0*b.x+r*u 0)+u 2)+(u 4*b.v+b.u*u 6)))-(((2*r*0)*(b.x^2)+(r^2)*(2*b.x*u 0))+(2*b.u*u 4)))-((2*(-b.j)*u 2)+(2*b.v*u 6)))+0)=0 :=
    congrFun hs 6
  have h7 : (((u 1*b.t+b.y*u 3)-u 0)-(0*(-b.j)+r*u 2))=0 :=
    congrFun hs 7
  rw [show r*b.x+ -b.j+b.u*b.v=1 from b.main] at h6
  have hh : r*u 0+u 2+u 4*b.v+b.u*u 6=0 := by linear_combination (h6+h4+h5)/2
  have hm : b.A*u 0+b.B*u 2=0 := by
    unfold A B
    linear_combination -b.y*b.t*h7+b.t^2*h0/2+b.y^2*h1/2
  have hn : b.C*u 0+b.D*u 2=0 := by
    unfold C D
    linear_combination b.u*b.v*hh-b.v^2*h5/2-b.u^2*h4/2
  obtain ⟨hd,he⟩ := b.positive
  have e0 : u 0=0 := by
    apply mul_left_cancel₀ he.ne'
    linear_combination b.D*hm-b.B*hn
  have e2 : u 2=0 := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination hn-b.C*e0
  have e1 : u 1=0 := by
    apply mul_left_cancel₀ b.yp.ne'
    linear_combination h0/2-b.x*e0
  have e3 : u 3=0 := by
    apply mul_left_cancel₀ b.tp.ne'
    linear_combination h1/2+r^2*b.j*e2
  have e4 : u 4=0 := by
    apply mul_left_cancel₀ b.up.ne'
    linear_combination h5/2-r^2*b.x*e0
  have e6 : u 6=0 := by
    apply mul_left_cancel₀ b.vp.ne'
    linear_combination h4/2+b.j*e2
  funext i
  fin_cases i <;> simp [*]

include b in
theorem neighborhood : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,r), ∃ p, system x.1 x.2 p=0 := by
  apply near_root smooth b.root
  intro u h
  obtain ⟨h₁,h₂,h₃⟩ := reduce_deriv r (p:=b.start) rfl rfl h
  exact b.kernel h₁ h₂ h₃

end Skew.Seed

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Seed.positive
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Seed.kernel
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.Seed.neighborhood
