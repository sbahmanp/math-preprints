import SideOpen
import Paths

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 5000000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


/-- The two signed choices of each scale. -/
def neg (s : Bool) (h : ℝ) : ℝ := if s then -h else h
def adjust (s e : Bool) (p : Point) : Point :=
  ![p 0,p 1,neg e (p 2),p 3,neg s (p 4),p 5,neg e (neg s (p 6)),p 7]

lemma twice (s : Bool) (h : ℝ) : neg s (neg s h)=h := by cases s <;> simp [neg]
lemma neg_mul (s : Bool) (x y : ℝ) : neg s x*y=x*neg s y := by cases s <;> simp [neg]
lemma neg_ne (s : Bool) {x : ℝ} (hx : x≠0) : neg s x≠0 := by cases s <;> simp [neg,hx]
lemma neg0 (s : Bool) : neg s 0=0 := by cases s <;> simp [neg]
lemma neg_cont (s : Bool) : Continuous (neg s) := by cases s <;> unfold neg <;> simp <;> fun_prop

lemma adjust_cont (s e : Bool) : Continuous (adjust s e) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [adjust] <;> first | fun_prop | (cases s <;> cases e <;> simp [neg] <;> fun_prop)

lemma adjust_twice (s e : Bool) (p : Point) : adjust s e (adjust s e p)=p := by
  funext i
  fin_cases i <;> cases s <;> cases e <;> simp [adjust,neg]

lemma adjust_coordinates (s e : Bool) (h r : ℝ) (p : Point) :
    rescale h r (adjust s e p)=rescale (neg s h) (neg e r) p := by
  cases s <;> cases e <;> simp [adjust,rescale,neg]

lemma adjust_system (s e : Bool) (h r : ℝ) (p : Point) :
    system h r (adjust s e p)=system (neg s h) (neg e r) p := by
  cases s <;> cases e <;> simp [system,ir,ri,rr,pp,adjust,neg]

def Standard (p : Point) := 0≤p 0 ∧ 0≤p 3 ∧ 0≤p 5 ∧ 0≤p 7
def Normal (h r : ℝ) (p : Point) := system h r p=0 ∧ Standard p
abbrev Ind := Bool × Bool × Bool

lemma standard_adjust (s e : Bool) (p : Point) : Standard (adjust s e p) ↔ Standard p := by
  simp [adjust,Standard]

lemma normalized {h r : ℝ} {p : Point} (hr : Normal h r p) (s e : Bool) :
    Normal (neg s h) (neg e r) (adjust s e p) :=
  ⟨by rw [adjust_system,twice,twice,hr.1],(standard_adjust _ _ _).mpr hr.2⟩

structure Range (h : ℝ) : Prop where
  pos : 0<h
  upper : h<1/3

variable {h : ℝ}

lemma Range.valid (hh : Range h) (s : Bool) :
    neg s h≠0 ∧ -(1/3:ℝ)<neg s h ∧ neg s h≤2/5 := by
  have hp := hh.pos
  have hl := hh.upper
  cases s <;> simp [neg] <;> constructor <;> first | linarith | (constructor <;> linarith)

abbrev Data (h : ℝ) := ∀ s : Bool, Side.Seed (neg s h)
abbrev Graphs := Bool → Bool → ℝ → Point
def Covers (d : Data h) (g : Graphs) :=
  ∀ s i, Chart (neg s h) (start (d s) i) (g s i)

theorem curves (hh : Range h) : ∃ (d : Data h) (g : Graphs), Covers d g := by
  classical
  let d : Data h := fun s => Classical.choice (signed_seed (hh.valid s).2.1)
  have hs (s i : Bool) := chart (start_root (d s) i) (start_simple (d s) i)
  choose g hg using hs
  exact ⟨d,g,hg⟩

def branch (g : Graphs) (j : Ind) (r : ℝ) :=
  adjust j.1 j.2.1 (g j.1 j.2.2 (neg j.2.1 r))

def point (h : ℝ) (g : Graphs) (j : Ind) (r : ℝ) := rescale h r (branch g j r)

lemma representation (g : Graphs) (s e i : Bool) (h r : ℝ) :
    point h g (s,e,i) r=rescale (neg s h) (neg e r) (g s i (neg e r)) :=
  adjust_coordinates _ _ _ _ _

end FHTransfer.Branches
#print axioms FHTransfer.Branches.twice
#print axioms FHTransfer.Branches.neg_mul
#print axioms FHTransfer.Branches.neg_ne
#print axioms FHTransfer.Branches.neg0
#print axioms FHTransfer.Branches.neg_cont
#print axioms FHTransfer.Branches.adjust_cont
#print axioms FHTransfer.Branches.adjust_twice
#print axioms FHTransfer.Branches.adjust_coordinates
#print axioms FHTransfer.Branches.adjust_system
#print axioms FHTransfer.Branches.standard_adjust
#print axioms FHTransfer.Branches.normalized
#print axioms FHTransfer.Branches.Range.valid
#print axioms FHTransfer.Branches.curves
#print axioms FHTransfer.Branches.representation
