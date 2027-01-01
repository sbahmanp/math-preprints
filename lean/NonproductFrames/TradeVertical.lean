import TradeCriterion
import PairHand

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type}

def mate (T : Type) : Equiv.Perm (Site T) :=
  ⟨twin,twin,twin_involutive,twin_involutive⟩

lemma mate_pairing (T : Type) : Pairing (mate T) := ⟨twin_involutive,twin_ne_self⟩

variable [DecidableEq T] {X Y : Matrix (Site T) (Site T) ℂ}

def flipVertical (X : Matrix (Site T) (Site T) ℂ) : Matrix (Site T) (Site T) ℂ :=
  Matrix.of (fun i j => if i.1=j.1 then -X i j else X i j)

lemma flip_moves (h : Switch X Y) : Switch (flipVertical X) (flipVertical Y) := by
  obtain ⟨a,ha,hs⟩ := h
  refine ⟨a,ha,?_⟩
  intro i j
  simp only [Equiv.refl_apply] at hs ⊢
  by_cases h : i.1=j.1 <;> simp [flipVertical,h,hs]

lemma paired_flip (A C : T → T → ℂ) :
    Moves (flipVertical (Matrix.of (paired A C))) (-(Matrix.of (paired A C))) (mate T) := by
  refine ⟨fun i => if i.2 then -1 else 1,fun i => by dsimp;split <;> simp,?_⟩
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> by_cases h : i=j <;> simp [flipVertical,paired,h,mate,twin]

variable [Fintype T]

lemma flip_matching (hx : Conference X) : Matching X (flipVertical X) (mate T) := by
  refine ⟨twin_involutive,twin_ne_self,?_⟩
  intro i j
  constructor
  · intro h
    by_cases he : i.1=j.1
    · apply same_site _ he
      rintro rfl
      exact h (by simp [flipVertical,hx.diag])
    exact False.elim (h (by simp [flipVertical,he]))
  rintro rfl
  have h := (phase_of_conference hx).nz (twin_ne_self i).symm
  change X i (twin i) ≠ (if i.1=(twin i).1 then -X i (twin i) else X i (twin i))
  rw [if_pos (show i.1=(twin i).1 from rfl)]
  intro he
  exact h (by linear_combination he/2)

theorem flip_conference (hx : Conference X) (hc : Coherent X) : Conference (flipVertical X) := by
  obtain ⟨A,C,_,_,h⟩ := (coherent_iff (phase_of_conference hx)).mp hc
  let Y := Matrix.of (paired A C)
  have hg : Switch X Y := h
  have hy : Conference Y := move_square hx hg.symm
  have hk := move_square (neg_conference hy) (paired_flip A C)
  exact move_square hk (flip_moves hg)

lemma vertical_blocks (hx : Conference X) (hy : Conference (flipVertical X))
    (hv : Vertical X) {i j : T} (h : i≠j) :
    X (i,true) (j,false)=X (i,false) (j,true) ∧
    X (i,true) (j,true)= -X (i,false) (j,false) := by
  have a := (flip_matching hx).intertwine hx hy (i,false) (j,false)
  have b := (flip_matching hx).intertwine hx hy (i,false) (j,true)
  unfold Vertical at hv
  have hl (k : T) : X (k,true) (k,false)= -I := by
    rw [←hx.herm,hv,Complex.conj_I]
  simp [jump,flipVertical,mate,twin,h,hv,hl] at a b
  have hn : 2*I≠0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination b
  apply mul_left_cancel₀ hn
  linear_combination a

end FHTransfer.Trades
#print axioms FHTransfer.Trades.mate_pairing
#print axioms FHTransfer.Trades.flip_moves
#print axioms FHTransfer.Trades.paired_flip
#print axioms FHTransfer.Trades.flip_matching
#print axioms FHTransfer.Trades.flip_conference
#print axioms FHTransfer.Trades.vertical_blocks
