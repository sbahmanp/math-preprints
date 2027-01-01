import TradeLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T] {X Y : Matrix T T ℂ} {m : Equiv.Perm T}

lemma unit_midpoint {a b c : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (he : (a-b)+(a-c)=0) : a=b := by
  have h : c=2*a-b := by linear_combination -he
  subst c
  have hh := unit_cancel hc
  rw [map_sub,map_mul,map_ofNat] at hh
  have hz : (a-b)*conj (a-b)=0 := by
    rw [map_sub]
    linear_combination -unit_cancel ha + (unit_cancel hb + hh)/2
  rcases mul_eq_zero.mp hz with h|h
  · exact sub_eq_zero.mp h
  exact sub_eq_zero.mp ((map_eq_zero _).mp h)

/-- The two columns omitted in a comparison across different pairs
always carry different triple products. -/
lemma Matching.gap (h : Matching X Y m) (hx : Conference X) (hy : Conference Y)
    {i j : T} (he : Edge m i j) : tri X i j (m i)≠tri X i j (m j) := by
  intro ht
  have h0 := phase_of_conference hx
  have hn : conj (X i j)≠0 := (map_ne_zero _).mpr (h0.nz he.1)
  have h1 := mul_right_cancel₀ hn ht
  unfold Obstruction.ratio at h1
  rw [hx.herm,hx.herm] at h1
  have h2 := h.intertwine hx hy i (m j)
  rw [h.off (m.injective.ne (show j≠i from he.1.symm))] at h2
  unfold jump at h2
  rw [h.back] at h2
  have h3 : (X i (m i)*X (m j) j-Y i (m i)*X (m j) j)+
      (X i (m i)*X (m j) j-X i (m i)*Y (m j) j)=0 := by
    apply mul_left_cancel₀ (h0.nz he.2.symm)
    linear_combination (X (m j) j-Y (m j) j)*h1 + X (m j) j*h2
  have e := unit_midpoint
    (by rw [norm_mul,hx.unit _ _ (h.free i).symm,hx.unit _ _ (h.free j),one_mul])
    (by rw [norm_mul,hy.unit _ _ (h.free i).symm,hx.unit _ _ (h.free j),one_mul])
    (by rw [norm_mul,hx.unit _ _ (h.free i).symm,hy.unit _ _ (h.free j),one_mul]) h3
  exact ((h.edges i _).mpr rfl) (mul_right_cancel₀ (h0.nz (h.free j)) e)

end FHTransfer.Trades
#print axioms FHTransfer.Trades.unit_midpoint
#print axioms FHTransfer.Trades.Matching.gap
