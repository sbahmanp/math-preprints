import Axes

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Validation.Example

def wave (u : ℝ) : ℂ := ⟨Real.cos u,Real.sin u⟩

variable {u v : ℝ} {x y : ℂ}

lemma wave_add (u v : ℝ) : wave (u+v)=wave u*wave v := by
  apply Complex.ext <;> simp [wave,Real.cos_add,Real.sin_add]
  ring

lemma wave_neg (u : ℝ) : wave (-u)=conj (wave u) := by
  apply Complex.ext <;> simp [wave]

def Along (x : ℂ) (u : ℝ) := x=wave u ∨ x= -wave u

lemma Along.mul (hu : Along x u) (hv : Along y v) : Along (x*y) (u+v) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [Along,wave_add]

lemma Along.star (hu : Along x u) : Along (conj x) (-u) := by
  rcases hu with rfl|rfl <;> simp [Along,wave_neg]

lemma Along.diff (hu : Along x u) (hv : Along y v) : Along (x*conj y) (u-v) := by
  rw [sub_eq_add_neg]; exact hu.mul hv.star

lemma Along.re (hu : Along x u) (h : Visible u) : x.re≠0 := by
  rcases hu with rfl|rfl <;> simp [wave,show Real.cos u≠0 from h]

lemma Along.im (hu : Along x u) (h : x.im=0) : Real.sin u=0 := by
  rcases hu with rfl|rfl <;> simpa [wave] using h

lemma Along.plus (hu : Along x u) (hv : Along y v) (h : Visible (u-v)) :
    x*x≠ -(y*y) := by
  intro he
  have hs : x^2=(I*y)^2 := by rw [mul_pow,I_sq,neg_one_mul,sq,sq,he]
  apply (hu.diff hv).re h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl|rfl <;> simp [mul_re,mul_im] <;> ring

lemma Along.minus (hu : Along x u) (hv : Along y v) (he : x*x=y*y) :
    Real.sin (u-v)=0 := by
  apply (hu.diff hv).im
  rw [←sq,←sq] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl|rfl <;> simp [mul_im] <;> ring

lemma sine_coord {s t : ℝ} (hu : s^2+t^2=1) (ht : 0<t) :
    Real.sin (Real.arcsin s)=s ∧ Real.cos (Real.arcsin s)=t := by
  refine ⟨Real.sin_arcsin (by nlinarith) (by nlinarith),?_⟩
  rw [Real.cos_arcsin,show 1-s^2=t^2 by linarith,Real.sqrt_sq ht.le]

structure Upright (p : Point) : Prop where
  x : 0<p 0
  t : 0<p 3
  b : 0<p 5
  d : 0<p 7

def theta (p : Point) := Real.arcsin (p 1)
def beta (p : Point) := Real.arcsin (p 2)
def alpha (p : Point) := Real.arcsin (p 4)
def gamma (p : Point) := Real.arcsin (p 6)

variable {p : Point}

lemma along_palette (hu : UnitPairs p) (hq : Upright p) (i : Fin 8) :
    Along (palette p i) (bearing (theta p) (beta p) (alpha p) (gamma p) i) := by
  obtain ⟨xs,xc⟩ := sine_coord (show p 1^2+p 0^2=1 by rw [add_comm];exact hu.x) hq.x
  obtain ⟨zs,zc⟩ := sine_coord hu.w hq.t
  obtain ⟨as',ac⟩ := sine_coord hu.a hq.b
  obtain ⟨cs,cc⟩ := sine_coord hu.c hq.d
  suffices palette p i = (if i=4 ∨ i=7 then -wave (bearing (theta p) (beta p) (alpha p) (gamma p) i)
      else wave (bearing (theta p) (beta p) (alpha p) (gamma p) i)) by
    split_ifs at this
    · exact Or.inr this
    exact Or.inl this
  fin_cases i <;> apply Complex.ext <;>
    simp +decide [palette,bearing,theta,beta,alpha,gamma,wave,Real.sin_sub,Real.cos_sub,
      Real.sin_add,Real.cos_add,xs,xc,zs,zc,as',ac,cs,cc] <;> ring

theorem angles_separate (hu : UnitPairs p) (hq : Upright p)
    (f : Regular (theta p) (beta p) (alpha p) (gamma p)) :
    Separated (palette p) := by
  have h := along_palette hu hq
  refine ⟨palette_unit hu,flip_val _,?_,?_,?_⟩
  · intro i j k
    exact (((h i).mul (h j)).mul (h k)).re
      (f.triple (bearing_angle i) (bearing_angle j) (bearing_angle k))
  · intro i j _
    exact (h i).plus (h j) (f.pair (bearing_angle i) (bearing_angle j))
  intro i j hi he
  exact f.indices i j hi ((h i).minus (h j) he)

end FHTransfer.Family
#print axioms FHTransfer.Family.along_palette
#print axioms FHTransfer.Family.angles_separate
