import TradeOpposition

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point} {e : Equiv.Perm (Site (F × G))}

lemma Rival.line_fixed (h : Rival (sheet (tile K L (gridA p))) e)
    (ht : Respects e) (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hn : 5≤Fintype.card G) {x y : F × G} (hx : induced e x≠x)
    (hxy : x≠y) (hf : induced e x≠y) (he : x.1=y.1) : induced e y=y := by
  by_contra hy
  obtain ⟨u,h1,h2,h3,h4⟩ := leave_four hn x.2 (induced e x).2 y.2 (induced e y).2
  let z := (x.1,u)
  have ne (s : F × G) (a : s.2≠u) : s≠z := fun g => a (congrArg Prod.snd g)
  have a := (h.axis ht hk hl hs hx hxy hf he).2.2
  have b := (h.axis ht hk hl hs hx (ne x h1) (ne _ h2) rfl).2.2
  have c := (h.axis ht hk hl hs hy (ne y h3) (ne _ h4) he.symm).2.2
  cases ha : (e (x,false)).2 <;> cases hb : (e (y,false)).2 <;> cases hc : (e (z,false)).2 <;>
    simp [ha,hb,hc] at a b c

theorem Rival.stationary (h : Rival (sheet (tile K L (gridA p))) e)
    (ht : Respects e) (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hn : 5≤Fintype.card G) (x : F × G) : induced e x=x := by
  by_contra hx
  have he (y : F × G) (hy : x≠y) (hz : induced e x≠y) (hg : x.1=y.1) :
      (induced e x).1=y.1 ∧ tile K L (gridA p) (y-x)=tile K L (gridA p) (induced e x-y) := by
    obtain ⟨a,b,_⟩ := h.axis ht hk hl hs hx hy hz hg
    rw [h.line_fixed ht hk hl hs hn hx hy hz hg] at a b
    exact ⟨a,b⟩
  obtain ⟨v,hv,hw⟩ := third_choice (by omega) x.2 (induced e x).2
  have hf : (induced e x).1=x.1 := (he (x.1,v) (fun g => hv (congrArg Prod.snd g))
    (fun g => hw (congrArg Prod.snd g)) rfl).1
  have hg : (induced e x).2≠x.2 := fun g => hx (Prod.ext hf g)
  apply no_opposition hl (by omega) (sub_ne_zero.mpr hg)
  intro u hu hd
  let y : F × G := (x.1,u+x.2)
  have h1 : y.2-x.2=u := add_sub_cancel_right _ _
  have h2 : (induced e x).2-y.2=(induced e x).2-x.2-u := by dsimp [y];abel
  have hy : x≠y := fun g => hu (h1.symm.trans (sub_eq_zero.mpr (congrArg Prod.snd g.symm)))
  have hz : induced e x≠y := fun g => hd (h1.symm.trans
    (congrArg (fun t : F × G => t.2-x.2) g.symm))
  have h3 := (he y hy hz rfl).2
  have h4 : y-x=(0,u) := Prod.ext (sub_eq_zero.mpr rfl) h1
  have h5 : induced e x-y=(0,(induced e x).2-x.2-u) := Prod.ext (sub_eq_zero.mpr hf) h2
  rw [h4,h5,second_value K L _ hu,second_value K L _ (sub_ne_zero.mpr hd.symm)] at h3
  exact mul_left_cancel₀ (axial_nonzero hs).2 (add_left_cancel h3)

theorem Rival.unique (h : Rival (sheet (tile K L (gridA p))) e)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hm : Fintype.card F=3 ∨ 6≤Fintype.card F) (hn : 6≤Fintype.card G) :
    e=mate (F × G) := by
  have ht : Respects e := h.preserves hk hl hs hm hn
  ext x : 1
  have he : (e x).1=x.1 := by
    rcases x with ⟨x,_|_⟩
    · exact h.stationary ht hk hl hs (by omega) x
    change (e (twin (x,false))).1=x
    rw [ht]
    exact h.stationary ht hk hl hs (by omega) x
  exact same_site (h.pairing.free x).symm he.symm

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Rival.line_fixed
#print axioms FHTransfer.Trades.Rival.stationary
#print axioms FHTransfer.Trades.Rival.unique
