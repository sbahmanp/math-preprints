import TradeFiber

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} {X : Site T → Site T → ℂ} {m : Equiv.Perm (Site T)}

lemma Rival.transported_product (h : Rival X m) (hu : Phase X) (hc : Coherent X)
    {x z : Site T} (a : Edge m x (other m x))
    (b : Edge m x z) (c : Edge m (other m x) z)
    (d : Edge m x (other m z)) (f : Edge m (other m x) (other m z))
    (g : (m x).1≠(m z).1) :
    tri X x (other m x) z * tri X x (other m x) (other m z)=1 := by
  have he := h.reverse _ _ _ a b c
  have he' := h.reverse _ _ _ a d f
  rw [h.pairing.map_other] at he
  rw [h.pairing.map_other,h.pairing.map_other] at he'
  have hl : tri X x (other m x) (other m z)=conj (tri X x (other m x) z) := by
    rw [he',he,map_neg]
    exact congrArg Neg.neg (hc _ _ g).2
  rw [hl,unit_cancel (hu.tri_unit a.1 b.1 c.1)]

variable {H : Type} [AddCommGroup H] [DecidableEq H] {A : H → ℂ}

def spin (A : H → ℂ) (x y : Site H) : ℂ :=
  (if x.2=y.2 then 1 else -1)*conj (sheet A x y)^2

lemma row_pair_product (ha : Clear A) {x z : Site H} (h : x.1≠z.1) :
    sheet A x z * sheet A x (twin z)=(if x.2 then -1 else 1) := by
  have hg := unit_cancel (ha.unit _ (sub_ne_zero.mpr h))
  rcases x with ⟨x,_|_⟩ <;> rcases z with ⟨z,_|_⟩ <;> simp only at h hg <;>
    simp [sheet,h,twin,mul_comm,hg]

lemma natural_product (ha : Clear A) {x y z : Site H} (a : x.1≠z.1) (b : y.1≠z.1) :
    tri (sheet A) x y z * tri (sheet A) x y (twin z)=spin A x y := by
  let B := sheet A
  calc
    _ = (B x z*B x (twin z))*conj (B y z*B y (twin z))*conj (B x y)^2 := by
      simp only [B,map_mul,tri,Obstruction.ratio]
      ring
    _ = _ := by
      unfold B
      rw [row_pair_product ha a,row_pair_product ha b]
      unfold spin
      cases h1 : x.2 <;> cases h2 : y.2 <;> simp

lemma spin_not_cubic (ha : Clear A) {x y : Site H} (h : x.1≠y.1) (ht : x.2≠y.2) :
    spin A x y^3≠1 := by
  let z := A (x.1-y.1)
  have hu : (z*z*z).re≠0 := ha.safe _ _ _ (sub_ne_zero.mpr h) (sub_ne_zero.mpr h) (sub_ne_zero.mpr h)
  have hw : spin A x y= -z^2 := by simp [spin,sheet,ht,h,z]
  intro he
  rw [hw] at he
  have hh : (z*z*z)^2=I^2 := by rw [Complex.I_sq];linear_combination -he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with H|H <;> exact hu (by rw [H];simp)

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Rival.transported_product
#print axioms FHTransfer.Trades.row_pair_product
#print axioms FHTransfer.Trades.natural_product
#print axioms FHTransfer.Trades.spin_not_cubic
