import Rates

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {h : ℝ} {d : Data h} {g : Graphs}

lemma base_strict (d : Data h) (hh : Range h) : baseValue d false^2<baseValue d true^2 := by
  have hf := (d false).scale
  have ht := (d true).scale
  have hp := hh.pos
  simp [neg] at hf ht
  have a : (d false).u<1 := by nlinarith only [hf,hp,(d false).up]
  have b : 1<(d true).u := by nlinarith only [ht,hp,(d true).up]
  simp [baseValue,neg,mul_pow]
  exact mul_lt_mul_of_pos_left (by nlinarith only [a,b,(d false).up]) (by positivity)

lemma slope_strict (d : Data h) (hh : Range h) (s : Bool) :
    |slope0 (d s) true| < |slope0 (d s) false| := by
  have hb := (d s).bp
  have hy := (d s).yp
  have hu := (d s).up
  have hl := side_small (d s) (hh.valid s).2.1 (hh.valid s).2.2
  simp [slope0,abs_of_pos hb,abs_of_pos hy,abs_of_pos hu]
  nlinarith only [mul_lt_mul_of_pos_left hl (mul_pos hb hy)]

lemma slope_separate (d : Data h) (hh : Range h) {s e i f k : Bool}
    (h : neg e (slope0 (d s) i)=neg f (slope0 (d s) k)) : e=f ∧ i=k := by
  have ha : |slope0 (d s) i|=|slope0 (d s) k| := by
    have hx := congrArg (fun a : ℝ => |a|) h
    cases e <;> cases f <;> simpa [neg] using hx
  have hb := slope_strict d hh s
  have he : i=k := by cases i <;> cases k <;> first | rfl | exact (hb.ne ha).elim | exact (hb.ne' ha).elim
  subst k
  have hc : slope0 (d s) i≠0 := by
    cases i <;> simp [slope0,(d s).bp.ne',(d s).yp.ne',(d s).up.ne',(hh.valid s).1]
  refine ⟨?_,rfl⟩
  cases e <;> cases f <;> first | rfl | (apply False.elim;apply hc; simp [neg] at h;linarith only [h])

end FHTransfer.Branches
#print axioms FHTransfer.Branches.base_strict
#print axioms FHTransfer.Branches.slope_strict
#print axioms FHTransfer.Branches.slope_separate
