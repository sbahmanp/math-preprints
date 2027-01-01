import TradeThree
import Rigidity

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} {e : Equiv.Perm (Site T)}

def Respects (e : Equiv.Perm (Site T)) := ∀ x, e (twin x)=twin (e x)

lemma Respects.distinct (h : Respects e) {x y : Site T} (hxy : x.1≠y.1) :
    (e x).1≠(e y).1 := by
  intro hg
  have he := same_site (e.injective.ne (fun h => hxy (congrArg Prod.fst h))) hg
  rw [←h] at he
  exact hxy (show (twin x).1=y.1 from congrArg Prod.fst (e.injective he.symm))

lemma Rival.across {B : Site T → Site T → ℂ} (h : Rival B e) (ht : Respects e)
    {x y : T} (hx : induced e x≠x) (hxy : x≠y) (hf : induced e x≠y) :
    linked B (x,false) (y,false)= -linked B (e (x,false)) (e (y,false)) := by
  have ha (w : T) (b : Bool) (c : Bool) (g : induced e x≠w) :
      (w,b)≠e (x,c) := by
    intro he
    cases c with
    | false => exact g (congrArg Prod.fst he.symm)
    | true =>
      change (w,b)=e (twin (x,false)) at he
      rw [ht] at he
      exact g (show (twin (e (x,false))).1=w from congrArg Prod.fst he.symm)
  unfold linked
  rw [←ht]
  exact h.reverse _ _ _ ⟨(twin_ne_self _).symm,ha x true false hx⟩
    ⟨fun g => hxy (congrArg Prod.fst g),ha y false false hf⟩
    ⟨fun g => hxy (show (twin (x,false)).1=y from congrArg Prod.fst g),ha y false true hf⟩

variable {H : Type} [AddCommGroup H] {A : H → ℂ}

lemma tint_reverse (h : reflected A=A) (x y : H) :
    tint (A (y-x))=tint (A (x-y)) := by
  rw [←neg_sub x y,←refl_entry h,tint,←map_mul,Complex.conj_re]
  rfl

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point} {m : Equiv.Perm (Site (F × G))}

lemma Rival.axis (h : Rival (sheet (tile K L (gridA p))) m) (ht : Respects m)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    {x y : F × G} (hx : induced m x≠x) (hxy : x≠y) (hf : induced m x≠y) (he : x.1=y.1) :
    (induced m x).1=(induced m y).1 ∧
    tile K L (gridA p) (y-x)=tile K L (gridA p) (induced m x-induced m y) ∧
    (m (x,false)).2≠(m (y,false)).2 := by
  have ha := tile_star K L (gridA p)
  have hsig := h.across ht hx hxy hf
  have h0 : (x,false).1≠(y,false).1 := hxy
  have h1 := ht.distinct h0
  have h2 : induced m x≠induced m y := h1
  have hre := congrArg Complex.re hsig
  have him := congrArg Complex.im hsig
  rw [linked,linked,tri_value h0,Complex.neg_re,tri_value h1] at hre
  rw [linked,linked,tri_im h0,Complex.neg_im,tri_im h1] at him
  let A := tile K L (gridA p)
  have hz : shade (A (y-x))=shade (A (induced m x-induced m y)) := by
    rw [←neg_sub x y,shaded_inverse ha,hre,neg_neg];rfl
  obtain ⟨a,_,b⟩ := axial_label hk hl hk hl hs (sub_ne_zero.mpr hxy.symm)
    (sub_ne_zero.mpr h2) (Or.inl (sub_eq_zero.mpr he.symm)) hz
  refine ⟨sub_eq_zero.mp (a.mp (sub_eq_zero.mpr he.symm)),b,?_⟩
  intro g
  rw [if_pos rfl,if_pos g,neg_neg] at him
  change -tint (A (x-y))=tint (A (induced m x-induced m y)) at him
  unfold A at him
  rw [←b,tint_reverse ha x y] at him
  exact axes_tinted hk hl hs hxy (Or.inl he) (by linarith only [him])

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Respects.distinct
#print axioms FHTransfer.Trades.Rival.across
#print axioms FHTransfer.Trades.tint_reverse
#print axioms FHTransfer.Trades.Rival.axis
