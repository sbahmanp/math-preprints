import TradeVertical

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T] {X : Matrix (Site T) (Site T) ℂ}

lemma coherent_vertical (hx : Conference X) (hy : Conference (flipVertical X))
    (hv : Vertical X) : Coherent X := by
  have hl (k : T) : X (k,true) (k,false)= -I := by rw [←hx.herm,hv k,Complex.conj_I]
  have hb {i j : T} (h : i≠j) := vertical_blocks hx hy hv h
  unfold Vertical at hv
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  change i≠j at h
  obtain ⟨e,g⟩ := hb h
  have he (a b : Bool) : X (j,b) (i,a)=conj (X (i,a) (j,b)) := (hx.herm _ _).symm
  cases s <;> cases t <;> simp [linked,tri,Obstruction.ratio,twin,he,hv,hl,e,g] <;> ring

/-- Reversing just the matching signs works exactly for the two
Hermitian block construction, after a diagonal change of phase. -/
theorem flip_iff (hx : Conference X) : Conference (flipVertical X) ↔ Coherent X := by
  refine ⟨?_,flip_conference hx⟩
  intro h
  obtain ⟨B,_,hv,hg⟩ := normalize_vertical (phase_of_conference hx)
  let Y := Matrix.of B
  have hh : Switch X Y := hg
  have hy : Conference Y := move_square hx hh.symm
  have hr : Conference (flipVertical Y) := move_square h (flip_moves hh.symm)
  exact (coherent_vertical hy hr hv).pass hh.symm

theorem natural_alternative (hx : Conference X) (hc : Coherent X)
    (hn : 3≤Fintype.card (Site T)) :
    Conference (flipVertical X) ∧
    distance X (flipVertical X)=Fintype.card (Site T) ∧
    Moves (-X) (flipVertical X) (mate T) ∧
    ∀ Y, Conference Y → Matching X Y (mate T) → Y=flipVertical X := by
  haveI : Nonempty (Site T) := Fintype.card_pos_iff.mp (by omega)
  have hy := flip_conference hx hc
  have hm := flip_matching hx
  exact ⟨hy,hm.exact_distance,hm.complement hx hy,
    fun _ hz hg => hg.unique hm hx hz hy hn⟩

end FHTransfer.Trades
#print axioms FHTransfer.Trades.coherent_vertical
#print axioms FHTransfer.Trades.flip_iff
#print axioms FHTransfer.Trades.natural_alternative
