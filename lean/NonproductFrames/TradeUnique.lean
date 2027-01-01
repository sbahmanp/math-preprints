import TradeOpposite

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T]
variable {X Y Z : Matrix T T ℂ} {m : Equiv.Perm T}

/-- Every alternative value is forced by any one of the other pairs. -/
lemma Matching.forced (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    {i j : T} (hi : i≠j) (hj : m i≠j) :
    X (m i) j*X (m i) (m j)*Y i (m i)= -(X i j*X i (m j)*X (m i) i) := by
  have h1 := h.intertwine hx hy i j
  have h2 := h.intertwine hx hy (m i) j
  have h3 := h.intertwine hx hy (m i) i
  rw [h.off hj.symm] at h1
  rw [h.off (show j≠m (m i) by rw [h.back];exact hi.symm),h.back] at h2
  rw [h.back] at h3
  apply mul_left_cancel₀ (h.nz (m i))
  linear_combination
    X (m i) j*X (m i) (m j)*h3 + X i j*X (m i) i*h2 - X (m i) j*X (m i) i*h1

theorem Matching.unique (h : Matching X Y m) (h' : Matching X Z m)
    (hx : Conference X) (hy : Conference Y) (hz : Conference Z) (ht : 3≤Fintype.card T) :
    Y=Z := by
  ext i j
  by_cases g : j=m i
  · subst j
    obtain ⟨k,hi,hk⟩ := third_choice ht i (m i)
    have h1 := nz_of_unit (hx.unit _ _ hk)
    have h2 := nz_of_unit (hx.unit _ _ (m.injective.ne hi))
    exact mul_left_cancel₀ (mul_ne_zero h1 h2)
      ((h.forced hx hy hi hk).trans (h'.forced hx hz hi hk).symm)
  exact (h.common g).symm.trans (h'.common g)

theorem nearest (hx : Conference X) (hy : Conference Y) (hd : X≠Y)
    (h : distance X Y≤Fintype.card T) :
    distance X Y=Fintype.card T ∧
      ∃ m, Matching X Y m ∧ Moves (-X) Y m ∧
        ∀ Z : Matrix T T ℂ, Conference Z → 3≤Fintype.card T → Matching X Z m → Z=Y := by
  obtain ⟨i,_⟩ := active_nonempty hd
  haveI : Nonempty T := ⟨i⟩
  obtain ⟨m,hm⟩ := minimum_matching hx hy hd h
  exact ⟨hm.exact_distance,m,hm,hm.complement hx hy,fun _ hz ht hm' => hm'.unique hm hx hz hy ht⟩

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Matching.forced
#print axioms FHTransfer.Trades.Matching.unique
#print axioms FHTransfer.Trades.nearest
