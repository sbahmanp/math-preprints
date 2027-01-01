import Chroma

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 800000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Family

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
variable {P Q : Type} [AddCommGroup P] [Fintype P] [DecidableEq P]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {U : Kernel P} {V : Kernel Q}
variable {p : Point} {b : Bool} {e : Site (F × G) ≃ Site (P × Q)}

lemma axes_tinted (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) {x y : F × G} (h : x≠y)
    (ha : x.1=y.1 ∨ x.2=y.2) : tint (tile K L (gridA p) (x-y))≠0 := by
  obtain ⟨i,hi,ht,hw⟩ := colors hk hl p (x-y) (sub_ne_zero.mpr h)
  have hi' : i.val<4 := by
    rcases ha with a|a
    · exact (hw.mpr (sub_eq_zero.mpr a)).2
    exact (ht.mpr (sub_eq_zero.mpr a)).trans (by decide)
  rw [hi]
  exact tint_axial hs (i:=i) hi'

lemma axis_triple (hk : alternating K.p) (hm : 4≤Fintype.card F) :
    ∃ x y : F, x≠0 ∧ y≠0 ∧ x≠y := by
  haveI : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0:F)
  obtain ⟨y,hy,h,_⟩ := second_sign hk hm hx
  exact ⟨x,y,hx,hy,h⟩

theorem Tracks.sheets (hc : Tracks b (tile K L (gridA p)) (tile U V (gridA p)) e)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p))
    (ht : ∀ i j, tile K L (gridA p) (i-j)=tile U V (gridA p) (induced e i-induced e j)) :
    b=false ∧ ∀ i, (e i).2=i.2 := by
  have h1 := all_recurrent (p:=p) hk hl hm hn
  have h2 := palette_clear hu hv hs
  let s (x : F × G) := (e (x,false)).2
  have hax (x y : F × G) (hn' : x≠y) (ha : x.1=y.1 ∨ x.2=y.2) :
      s x=s y ↔ b=false := hc.parity h1 h2 hn' (ht x y) (axes_tinted hk hl hs hn' ha)
  obtain ⟨x,y,hx,hy,h⟩ := axis_triple hk hm
  have hx' : (x,(0:G))≠0 := by simp [hx]
  have hy' : (y,(0:G))≠0 := by simp [hy]
  have h' : (x,(0:G))≠(y,0) := by simp [h]
  have hb : b=false := by
    by_contra hb'
    have hx0 := (hax _ _ hx' (Or.inr rfl)).not.mpr hb'
    have hy0 := (hax _ _ hy' (Or.inr rfl)).not.mpr hb'
    have hxy := (hax _ _ h' (Or.inr rfl)).not.mpr hb'
    cases h1' : s (x,0) <;> cases h2' : s (y,0) <;> cases h3' : s 0 <;>
      simp [h1',h2',h3'] at hx0 hy0 hxy
  subst b
  have hcst (i j : F × G) (ha : i.1=j.1 ∨ i.2=j.2) : s i=s j := by
    by_cases hij : i=j
    · exact congrArg s hij
    exact (hax i j hij ha).mpr rfl
  have h0 (i : F × G) : s i=s 0 :=
    (hcst i (i.1,0) (Or.inl rfl)).trans (hcst _ 0 (Or.inr rfl))
  have hpos (i : F × G) : s i=false := by
    rw [h0]
    cases hs0 : s 0
    · rfl
    exact (hc.not_swapped (palette_clear hk hl hs) h' hy' hx' ht
      (fun j => (h0 j).trans hs0)).elim
  refine ⟨rfl,?_⟩
  rintro ⟨i,_|_⟩
  · exact hpos i
  change (e (twin (i,false))).2=true
  rw [hc.twins h1 h2]
  change (!s i)=true
  rw [hpos];rfl

theorem Tracks.rigid (hc : Tracks b (tile K L (gridA p)) (tile U V (gridA p)) e)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p)) :
    b=false ∧ ∃ (g : F ≃ P) (k : G ≃ Q), Carries K U g ∧ Carries L V k ∧
      ∀ i, e i=((g i.1.1,k i.1.2),i.2) := by
  obtain ⟨f,hf,hf'⟩ := hc.descend (all_recurrent hk hl hm hn) (palette_clear hu hv hs)
  have hi : InducedIso K L U V p f := hf'
  obtain ⟨g,k,hg⟩ := hi.split hk hl hu hv hs
  obtain ⟨h1,h2⟩ := hi.carries hk hl hu hv hs hg
  have hh (x : F × G) : induced e x=(g x.1,k x.2) := (hf (x,false)).symm.trans (hg x)
  have ht (i j : F × G) : tile K L (gridA p) (i-j)=
      tile U V (gridA p) (induced e i-induced e j) := by
    rw [hh,hh];exact h1.tiles h2 p i j
  obtain ⟨a,h3⟩ := hc.sheets hm hn hk hl hu hv hs ht
  exact ⟨a,g,k,h1,h2,fun i => Prod.ext ((hf i).symm.trans (hg i.1)) (h3 i)⟩

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.axes_tinted
#print axioms FHTransfer.Recognition.axis_triple
#print axioms FHTransfer.Recognition.Tracks.sheets
#print axioms FHTransfer.Recognition.Tracks.rigid
