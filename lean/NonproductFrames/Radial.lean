import Drift

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Validation.Example

abbrev Parameter := ℝ × ℝ

/-- Radial coordinates t=h+r, s=r/(h+r). -/
def H (w : Parameter) := w.1*(1-w.2)
def R (w : Parameter) := w.1*w.2

def physical (w : Parameter) (p : Point) := rescale (H w) (R w) p
def equations (z : Ambient 8) := system (H z.1) (R z.1) z.2

/-- A predicate on parameters only. No assertion is needed outside the positive quadrant. -/
def Solved (w : Parameter) :=
  0<H w → 0<R w → ∃ p, equations (w,p)=0 ∧ Free (physical w p)

lemma smooth_radial : ContDiff ℝ 1 equations := by
  have hh : ContDiff ℝ 1 (fun z : Ambient 8 => ((H z.1,R z.1),z.2)) := by
    unfold H R
    fun_prop
  exact Skew.smooth.comp hh

lemma physical_cont : Continuous (fun z : Ambient 8 => physical z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply rescale_cont
  · apply Continuous.continuousAt; unfold H; fun_prop
  · apply Continuous.continuousAt; unfold R; fun_prop
  · exact continuous_snd.continuousAt

def radial_cross (w : Parameter) (p : Point) :=
  Cross (w.2*p 2) ((1-w.2)*p 4) (p 5) ((1-w.2)*R w*p 6) (p 7)
    ((H w*p 4)*(R w*H w*p 6))

structure Passage (w : Parameter) (p : Point) (q v : ℝ) : Prop where
  slope : Transverse (physical w p) q v
  up : 0<p 4
  size : |R w*p 6|<4*p 0*p 1*p 4
  cross : radial_cross w p

variable {w : Parameter} {p : Point} {q v : ℝ}

lemma radial_scale (hc : radial_cross w p) (ht : 0<w.1) :
    Cross (physical w p 2) (physical w p 4) (physical w p 5)
      (physical w p 6) (physical w p 7) (physical w p 4*physical w p 6) := by
  have hh := Cross.scale hc ht.ne'
  rw [show w.1*(w.2*p 2)=R w*p 2 by unfold R; ring,
      show w.1*((1-w.2)*p 4)=H w*p 4 by unfold H; ring,
      show w.1*((1-w.2)*R w*p 6)=R w*H w*p 6 by unfold H;ring] at hh
  exact hh

lemma from_passage (g : Passage w p q v) (hh : 0<H w) (hr : 0<R w)
    (he : equations (w,p)=0) {e : ℝ} (hs : 0<e)
    (hz : R w*p 2=e*q) (hc : R w*H w*p 6=e*v) : Free (physical w p) := by
  have ht : 0<w.1 := by
    have ha : H w+R w=w.1 := by unfold H R;ring
    linarith
  have hb : system (H w) (R w) p=0 := he
  exact g.slope.free (circles hb) (show last (physical w p)=0 from congrFun hb 7)
    hs hz hc (mul_pos hh g.up) (allow_big hh g.size) (radial_scale g.cross ht)

lemma simple_persist (he : equations (w,p)=0)
    (hs : ∀ u : Point, HasDerivAt (fun s => system (H w) (R w) (path p u s)) 0 0 → u=0)
    (hu : ∀ᶠ z : Ambient 8 in 𝓝 (w,p), 0<H z.1 → 0<R z.1 →
        equations z=0 → Free (physical z.1 z.2)) :
    ∀ᶠ x in 𝓝 w, Solved x := by
  have h := Tower.persist_in (x:=w) (p:=p) smooth_radial he hs hu
  filter_upwards [h] with x hx hh hr
  obtain ⟨v,he',hi⟩ := hx
  exact ⟨v,he',hi hh hr he'⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.smooth_radial
#print axioms FHTransfer.Family.physical_cont
#print axioms FHTransfer.Family.radial_scale
#print axioms FHTransfer.Family.from_passage
#print axioms FHTransfer.Family.simple_persist
