import Triangle

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {H : Type} [AddCommGroup H] [DecidableEq H] [Fintype H] {A : H → ℂ}
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] {b : P × Q ≃+ H}

/-- The common index obstruction holds with no divisibility restrictions on either axis. -/
theorem whole_grid (ha : Clear A) (ta : Thin A b) (tb : Thin A (AddEquiv.prodComm.trans b))
    (ho : ¬2∣Fintype.card H) : Primitive (sheet A) := by
  intro R C _ _ e h
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at hc
  have h1 := h.outer
  have hr : 3≤Fintype.card R := by
    by_contra hs
    have he : Fintype.card R=2 := by omega
    rw [he] at hc
    have := h.shape
    omega
  have hv (x : Site H) : (e x).1=(e (0,false)).1 := by
    have hs : (e x).1=(e (x.1,false)).1 := by
      rcases x with ⟨x,_|_⟩
      · rfl
      exact h.pair_all ha hr (x,true)
    rw [hs]
    obtain ⟨⟨i,j⟩,he⟩ := b.surjective x.1
    rw [←he,h.same_coset ha hr ta (b (i,j)) i,←map_sub,
      show (i,j)-(i,(0:Q))=((0:P),j) by ext <;> simp]
    rw [h.same_coset ha hr tb (b (0,j)) j]
    change (e (b (0,j)-b (0,j),false)).1=_
    rw [sub_self]
  haveI : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨r,he⟩ := exists_ne (e (0,false)).1
  apply he
  simpa using hv (e.symm (r,(e (0,false)).2))

open FHTransfer.Validation.Example
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}

theorem every_palette (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (h : Separated (palette p))
    (ho : ¬2 ∣ Fintype.card (F × G)) :
    Primitive (sheet (tile K L (gridA p))) := by
  have c := colors hk hl p
  have a : Painted (tile K L (gridA p)) (palette p) := by
    intro u hu
    obtain ⟨i,hi,_⟩ := c u hu
    exact ⟨i,hi⟩
  have b : Stripe (tile K L (gridA p)) (palette p) (AddEquiv.refl (F × G)) := by
    refine ⟨fun i => i.val<2,by intro i hi; omega,?_⟩
    intro u hu
    obtain ⟨i,hi,hj,_⟩ := c u hu
    exact ⟨i,hi,hj⟩
  have d : Stripe (tile K L (gridA p)) (palette p) (AddEquiv.prodComm : G × F ≃+ F × G) := by
    refine ⟨fun i => 2≤ i.val ∧ i.val<4,fun _ hi => hi.2,?_⟩
    intro u hu
    obtain ⟨i,hi,_,hj⟩ := c u hu
    exact ⟨i,hi,hj⟩
  have hh := tile_star K L (gridA p)
  exact whole_grid (a.clear hh h) (b.thin hh h) (d.thin hh h) ho

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.whole_grid
#print axioms FHTransfer.Obstruction.every_palette
