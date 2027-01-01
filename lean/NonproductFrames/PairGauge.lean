import CoreReject
import Duality

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.PairForm
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition

variable {T : Type} {B E D : T → T → ℂ}

/-- Hermitian zero diagonal and unimodular off the diagonal. -/
structure Phase (B : T → T → ℂ) : Prop where
  diag : ∀ i, B i i=0
  unit : ∀ i j, i≠j → ‖B i j‖=1
  herm : ∀ i j, B j i=conj (B i j)

lemma nz_of_unit {z : ℂ} (h : ‖z‖=1) : z≠0 := by
  intro he
  rw [he,norm_zero] at h
  exact zero_ne_one h

lemma unit_cancel {z : ℂ} (h : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',h]; norm_num

lemma Phase.nz (hb : Phase B) {i j : T} (h : i≠j) : B i j≠0 :=
  nz_of_unit (hb.unit i j h)

lemma Phase.tri_unit (hb : Phase B) {i j k : T} (h : i≠j) (g : i≠k) (f : j≠k) :
    ‖tri B i j k‖=1 := by
  simp [tri,Obstruction.ratio,hb.unit _ _ h,hb.unit _ _ g,hb.unit _ _ f]

def changeGauge (a : T → ℂ) (B : T → T → ℂ) (x y : T) := a x*B x y*conj (a y)

lemma Phase.change (hb : Phase B) {a : T → ℂ} (ha : ∀ x, ‖a x‖=1) :
    Phase (changeGauge a B) := by
  refine ⟨fun x => by simp [changeGauge,hb.diag],?_,?_⟩
  · intro i j h
    simp [changeGauge,ha,hb.unit i j h]
  intro i j
  simp only [changeGauge,hb.herm i j,map_mul,starRingEnd_self_apply]
  ring

def Switch (B E : T → T → ℂ) := Moves B E (Equiv.refl T)

lemma Switch.triangles (h : Switch B E) (x y z : T) : tri B x y z=tri E x y z :=
  Moves.triangle h x y z

lemma Switch.change (B : T → T → ℂ) {a : T → ℂ} (ha : ∀ x, ‖a x‖=1) :
    Switch (changeGauge a B) B := ⟨a,ha,fun _ _ => rfl⟩

lemma Switch.refl (B : T → T → ℂ) : Switch B B :=
  ⟨fun _ => 1,fun _ => norm_one,fun _ _ => by simp⟩

lemma Switch.symm (h : Switch B E) : Switch E B := by
  obtain ⟨a,ha,hs⟩ := h
  refine ⟨fun x => conj (a x),fun _ => by simp [ha],?_⟩
  intro x y
  simp only [Equiv.refl_apply] at hs ⊢
  rw [hs,starRingEnd_self_apply]
  calc
    E x y=E x y*(a x*conj (a x))*(a y*conj (a y)) := by rw [unit_cancel (ha x),unit_cancel (ha y)];ring
    _=_ := by ring

lemma Switch.trans (h : Switch B E) (g : Switch E D) : Switch B D := by
  obtain ⟨a,ha,hs⟩ := h
  obtain ⟨b,hb,ht⟩ := g
  refine ⟨fun x => a x*b x,fun _ => by simp [ha,hb],?_⟩
  intro x y
  simp only [Equiv.refl_apply] at hs ht ⊢
  rw [hs,ht,map_mul]
  ring

variable {X : Site T → Site T → ℂ}

/-- At every matched pair fix the vertical phase to i. -/
def Vertical (X : Site T → Site T → ℂ) := ∀ i, X (i,false) (i,true)=I

lemma normalize_vertical (h : Phase X) :
    ∃ E, Phase E ∧ Vertical E ∧ Switch X E := by
  let a (x : Site T) : ℂ := if x.2 then -I*X (x.1,false) (x.1,true) else 1
  have ha (x : Site T) : ‖a x‖=1 := by
    rcases x with ⟨i,_|_⟩ <;> simp [a,h.unit (i,false) (i,true) (by simp)]
  refine ⟨changeGauge a X,h.change ha,?_,(Switch.change X ha).symm⟩
  intro i
  have hh := unit_cancel (h.unit (i,false) (i,true) (by simp))
  simp [changeGauge,a]
  linear_combination I*hh

lemma unit_half {z : ℂ} (hz : ‖z‖=1) : ∃ w : ℂ, ‖w‖=1 ∧ w*w=z := by
  let w := Complex.exp (Complex.log z/2)
  have hw : w*w=z := by
    unfold w
    rw [←Complex.exp_add,add_halves,Complex.exp_log (nz_of_unit hz)]
  have h := congrArg norm hw
  rw [norm_mul,hz] at h
  exact ⟨w,by nlinarith [norm_nonneg w],hw⟩

end FHTransfer.PairForm
#print axioms FHTransfer.PairForm.nz_of_unit
#print axioms FHTransfer.PairForm.unit_cancel
#print axioms FHTransfer.PairForm.Phase.nz
#print axioms FHTransfer.PairForm.Phase.tri_unit
#print axioms FHTransfer.PairForm.Phase.change
#print axioms FHTransfer.PairForm.Switch.triangles
#print axioms FHTransfer.PairForm.Switch.change
#print axioms FHTransfer.PairForm.Switch.refl
#print axioms FHTransfer.PairForm.Switch.symm
#print axioms FHTransfer.PairForm.Switch.trans
#print axioms FHTransfer.PairForm.normalize_vertical
#print axioms FHTransfer.PairForm.unit_half
