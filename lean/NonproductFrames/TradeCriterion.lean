import TradeMove

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T]
variable {X Y : Matrix T T ℂ} {m : Equiv.Perm T}

lemma Matching.reverses (h : Matching X Y m) (hx : Conference X) (hy : Conference Y) :
    Reverses X m := fun _ _ _ a b c => h.triple hx hy a.2 b.2 c.2

lemma Matching.not_everywhere (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    (hn : 3≤Fintype.card T) : ¬Everywhere X m := by
  intro he
  haveI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have same (i j k : T) : tri X i j k=tri Y i j k := by
    have g := (h.complement hx hy).triangle (m i) (m j) (m k)
    have hh : tri (-X) (m i) (m j) (m k)= -tri X (m i) (m j) (m k) := tri_neg _ _ _
    rw [hh,h.back,h.back,h.back] at g
    exact (he i j k).trans g
  obtain ⟨i⟩ := ‹Nonempty T›
  obtain ⟨k,h1,h2⟩ := third_choice hn i (m i)
  have e := same i (m i) k
  have he1 := h.common h2.symm
  have he2 := h.common (show k≠m (m i) by rw [h.back];exact h1.symm)
  unfold tri Obstruction.ratio at e
  rw [←he1,←he2] at e
  have hz : X i k*conj (X (m i) k)≠0 := nz_of_unit (by
    rw [norm_mul,norm_conj,hx.unit _ _ h1,hx.unit _ _ h2,one_mul])
  exact ((h.edges _ _).mpr rfl) ((starRingEnd ℂ).injective (mul_left_cancel₀ hz e))

/-- At least three prescribed pairs. The sign test omits the matching
edges. At least one of the omitted triangles must fail the full test. -/
theorem matching_iff (hx : Conference X) (hp : Pairing m) (hn : 5≤Fintype.card T) :
    (∃ Y, Conference Y ∧ Matching X Y m) ↔ Reverses X m ∧ ¬Everywhere X m := by
  constructor
  · rintro ⟨Y,hy,h⟩
    exact ⟨h.reverses hx hy,h.not_everywhere hx hy (by omega)⟩
  rintro ⟨h,hnf⟩
  obtain ⟨Y,hy,hc,ho⟩ := h.extend hx hp hn
  have hd : X≠Y := by
    rintro rfl
    apply hnf
    intro i j k
    exact (hc.triangle i j k).trans (tri_neg _ _ _)
  exact ⟨Y,hy,matching_of_partial hx hy hp hd ho⟩

theorem exact_completion (hx : Conference X) (hp : Pairing m) (hn : 5≤Fintype.card T) :
    (∃! Y, Conference Y ∧ Matching X Y m) ↔ Reverses X m ∧ ¬Everywhere X m := by
  constructor
  · exact fun h => (matching_iff hx hp hn).mp h.exists
  intro h
  obtain ⟨Y,hy,hm⟩ := (matching_iff hx hp hn).mpr h
  exact ⟨Y,⟨hy,hm⟩,fun _ hz => hz.2.unique hm hx hz.1 hy (by omega)⟩

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Matching.reverses
#print axioms FHTransfer.Trades.Matching.not_everywhere
#print axioms FHTransfer.Trades.matching_iff
#print axioms FHTransfer.Trades.exact_completion
