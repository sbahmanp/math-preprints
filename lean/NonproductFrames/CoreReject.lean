import CoreRows
import Relate

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew
open FHTransfer.Obstruction FHTransfer.Validation.Example

variable {T U : Type} {B : T → T → ℂ} {E : U → U → ℂ}
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : G → ℂ}

/-- The entries in the frame row and column are one. -/
def bordered (C : T → T → ℂ) : Option T → Option T → ℂ
  | none, none => 0
  | some _, none | none, some _ => 1
  | some x, some y => C x y

/-- Each row has an off-diagonal entry shared with a different row
at the same off-diagonal column. -/
def Replicated (C : T → T → ℂ) :=
  ∀ x, ∃ y w, x≠y ∧ x≠w ∧ y≠w ∧ C x w=C y w

lemma unit_sheet (ha : Clear A) {x y : Site G} (hxy : x≠y) : ‖sheet A x y‖=1 := by
  by_cases h : x.1=y.1
  · rw [same_site hxy h]
    rcases x with ⟨x,_|_⟩ <;> simp [sheet,twin]
  exact (ha.signed h).norm ha

lemma Moves.norm {e : T ≃ U} (hc : Moves B E e) (x y : T) : ‖B x y‖=‖E (e x) (e y)‖ := by
  obtain ⟨a,ha,hs⟩ := hc
  rw [hs,norm_mul,norm_mul,norm_conj,ha,ha,mul_one,one_mul]

theorem Replicated.none_isolated {C : T → T → ℂ} (hr : Replicated C)
    (hu : ∀ i j, i≠j → ‖C i j‖=1) (x : Option T) :
    ¬Isolated (bordered C) none x := by
  intro hi
  cases x with
  | none => exact hi.1 rfl
  | some x =>
    obtain ⟨y,w,hxy,hxw,hyw,he⟩ := hr x
    apply Option.noConfusion (hi.2 (some y) (some w) (by simp [hxy]) (by simp)
      (by simp [hxw]) (by simp [hyw]) ?_)
    unfold tri Obstruction.ratio
    simp [bordered,he,Complex.mul_conj',hu y w hyw]

theorem reject_border (ha : Clear A) {C : T → T → ℂ} (hr : Replicated C) :
    ¬Congruent (sheet A) (bordered C) := by
  rintro ⟨e,he⟩
  have hu (i j : T) (hne : i≠j) : ‖C i j‖=1 := by
    have hl := he.norm (e.symm (some i)) (e.symm (some j))
    rw [unit_sheet ha (e.symm.injective.ne (by simp [hne])),e.apply_symm_apply,e.apply_symm_apply] at hl
    exact hl.symm
  obtain ⟨v,hv⟩ := e.surjective none
  have hi : Isolated (bordered C) (e v) (e (twin v)) := by
    apply (isolated_twin ha v).transport
    intro a b c d h
    rw [he.triangle a b c,he.triangle a b d,h]
  rw [hv] at hi
  exact hr.none_isolated hu _ hi

variable [DecidableEq T]

/-- The core square W ⊗ W + I ⊗ J − J ⊗ I. -/
def squareCore (W : T → T → ℂ) (x w : T × T) :=
  W x.1 w.1 * W x.2 w.2 + (if x.1=w.1 then 1 else 0) - (if x.2=w.2 then 1 else 0)

lemma third_choice [Fintype T] (hc : 3≤Fintype.card T) (x y : T) :
    ∃ z, x≠z ∧ y≠z := by
  by_contra! he
  have hs : (Finset.univ : Finset T)⊆{x,y} := by
    intro w _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases a : x=w
    · exact Or.inl a.symm
    exact Or.inr (he w a).symm
  have ht := Finset.card_le_card hs
  have h1 := Finset.card_insert_le x {y}
  rw [Finset.card_singleton] at h1
  rw [Finset.card_univ] at ht
  omega

lemma square_replicated [Fintype T] (hc : 3≤Fintype.card T) {W : T → T → ℂ}
    (hw : ∀ i, W i i=0) : Replicated (squareCore W) := by
  rintro ⟨a,b⟩
  obtain ⟨c,hbc,_⟩ := third_choice hc b b
  obtain ⟨d,hbd,hcd⟩ := third_choice hc b c
  exact ⟨(a,c),(a,d),by simp [hbc],by simp [hbd],by simp [hcd],
    by simp [squareCore,hbd,hcd,hw]⟩

theorem reject_square [Fintype T] (ha : Clear A) (hc : 3≤Fintype.card T)
    {W : T → T → ℂ} (hw : ∀ i, W i i=0) : ¬Congruent (sheet A) (bordered (squareCore W)) :=
  reject_border ha (square_replicated hc hw)

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.unit_sheet
#print axioms FHTransfer.Recognition.Moves.norm
#print axioms FHTransfer.Recognition.Replicated.none_isolated
#print axioms FHTransfer.Recognition.reject_border
#print axioms FHTransfer.Recognition.third_choice
#print axioms FHTransfer.Recognition.square_replicated
#print axioms FHTransfer.Recognition.reject_square
