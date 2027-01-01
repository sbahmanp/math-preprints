import QSField

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew

lemma undo_ir {h r m n : ℝ} (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) (p : Point) :
    ir h r p=(h^2/2)*(energy m n (rescale h r p)).1.2.1 := by
  have h₁ : m=1/h^2 := (eq_div_iff (by positivity)).mpr hm
  have h₂ : n=1/(r^2*h^2) := (eq_div_iff (by positivity)).mpr hn
  rw [h₁,h₂]
  simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,rescale,ir]
  field_simp
  ring

lemma undo_ri {h r m n : ℝ} (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) (p : Point) :
    ri h r p=((r*h)^2/2)*(energy m n (rescale h r p)).2.1.1 := by
  have h₁ : m=1/h^2 := (eq_div_iff (by positivity)).mpr hm
  have h₂ : n=1/(r^2*h^2) := (eq_div_iff (by positivity)).mpr hn
  rw [h₁,h₂]
  simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,rescale,ri]
  field_simp
  ring

lemma undo_rr {h r m n : ℝ} (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) (p : Point) :
    rr h r p=(1/2)*(energy m n (rescale h r p)).2.1.2.1 := by
  have h₁ : m=1/h^2 := (eq_div_iff (by positivity)).mpr hm
  have h₂ : n=1/(r^2*h^2) := (eq_div_iff (by positivity)).mpr hn
  rw [h₁,h₂]
  simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,rescale,rr]
  field_simp
  ring

lemma undo_pp {h r m n : ℝ} (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) (p : Point) :
    pp h r p=(1/4)*(energy m n (rescale h r p)).2.2.2.2 := by
  have h₁ : m=1/h^2 := (eq_div_iff (by positivity)).mpr hm
  have h₂ : n=1/(r^2*h^2) := (eq_div_iff (by positivity)).mpr hn
  rw [h₁,h₂]
  simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,rescale,pp]
  field_simp
  ring

end Skew

end FHTransfer.Bridge.Deform.PairsLift
