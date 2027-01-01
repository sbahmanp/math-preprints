import CoreWords
import GraphReject
import Duality

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew
open FHTransfer.Obstruction FHTransfer.Validation.Example

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : G → ℂ}
variable {T R : Type}

/-- The usual cyclic words when p is one cycle. -/
def Words (p : Equiv.Perm R) := {u : R → Fin 3 // ∀ i, u i=1 ↔ u (p i)=2}

def cyclicCore [Fintype R] [DecidableEq T] (p : Equiv.Perm R) (W : T → T → ℂ)
    (x w : R → T) : ℂ := by
  classical
  letI : Fintype (Words p) := by unfold Words; infer_instance
  exact wordSum (fun _ : Words p => 1) (fun a => a.val) (fun _ _ => W) x w

theorem reject_cycle [Fintype R] [DecidableEq T] [Fintype T]
    (ha : Clear A) (hc : 3≤Fintype.card T) {p : Equiv.Perm R} {i : R}
    (hi : i≠p i) {W : T → T → ℂ} (hw : ∀ t, W t t=0) :
    ¬Congruent (sheet A) (bordered (cyclicCore p W)) := by
  classical
  letI : Fintype (Words p) := by unfold Words; infer_instance
  have hk : p.symm i≠i := fun h => hi ((p.apply_symm_apply i).symm.trans (congrArg p h))
  have hu (a : Words p) : Adjacent (p.symm i) i (p i) a.val := by
    refine ⟨(a.property i).mp,?_⟩
    rw [a.property (p.symm i),p.apply_symm_apply]
    exact id
  exact reject_words (W:=fun _ _ => W) ha hc hi hk (fun _ : Words p => 1) hu (fun _ => hw)

lemma re_border (C : T → T → ℂ) : Congruent (-(bordered C)) (bordered (-C)) := by
  refine ⟨Equiv.refl _,fun i => if i.isSome then 1 else -1,?_,?_⟩
  · intro i;cases i <;> simp
  intro i j;cases i <;> cases j <;> simp [bordered]

theorem reject_border_variants (ha : Clear A) {C : T → T → ℂ} (hr : Replicated C) :
    ¬Congruent (sheet A) (bordered C) ∧ ¬Congruent (-sheet A) (bordered C) ∧
      ¬Congruent (mirror (sheet A)) (bordered C) := by
  have hn : ¬Congruent (-sheet A) (bordered C) := by
    intro hc
    have hr' : Replicated (-C) := by
      intro x
      obtain ⟨y,w,h1,h2,h3,he⟩ := hr x
      exact ⟨y,w,h1,h2,h3,by simp [he]⟩
    have h := hc.minus.trans (re_border C)
    rw [neg_neg] at h
    exact reject_border ha hr' h
  exact ⟨reject_border ha hr,hn,fun h => hn ((mirror_minus ha.herm).trans h)⟩

lemma tri_neg {C : T → T → ℂ} (x y z : T) :
    tri (-C) x y z= -tri C x y z := by simp [tri,Obstruction.ratio]

lemma FlatPair.minus {C : T → T → ℂ} {x y : T} (h : FlatPair C x y) :
    FlatPair (-C) x y := by
  refine ⟨h.ne,?_,?_⟩
  · intro z hx hy
    obtain ⟨w,h1,h2,h3,he⟩ := h.more z hx hy
    exact ⟨w,h1,h2,h3,by simp [tri_neg,he]⟩
  obtain ⟨a,ha⟩ := h.flat
  exact ⟨a,fun z hx hy => by simp [tri_neg,ha z hx hy]⟩

variable {F H : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    {K : Kernel F} {L : Kernel H} {p : Point}

theorem reject_flat_variants [Nontrivial F] [Nontrivial H]
    (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) {C : T → T → ℂ} {x y : T} (hp : FlatPair C x y) :
    let B := sheet (tile K L (gridA p))
    ¬Congruent B C ∧ ¬Congruent (-B) C ∧ ¬Congruent (mirror B) C := by
  intro B
  have hn : ¬Congruent (-B) C := by
    intro h
    have h' := h.minus
    rw [neg_neg] at h'
    exact reject_flat hk hl hs hp.minus h'
  exact ⟨reject_flat hk hl hs hp,hn,fun h => hn ((mirror_minus (tile_star K L _)).trans h)⟩

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.reject_cycle
#print axioms FHTransfer.Recognition.re_border
#print axioms FHTransfer.Recognition.reject_border_variants
#print axioms FHTransfer.Recognition.tri_neg
#print axioms FHTransfer.Recognition.FlatPair.minus
#print axioms FHTransfer.Recognition.reject_flat_variants
