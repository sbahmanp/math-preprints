import TradeRepeat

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

lemma frequent_second (hl : alternating L.p) (hn : 6≤Fintype.card G)
    (K : Kernel F) (p : Point) {u : F × G} (h : u.2≠0) :
    Repeated (tile K L (gridA p)) u := by
  rcases u with ⟨x,y⟩
  obtain ⟨b,c,hb,hc,h1,h2,h3,eb,ec⟩ := three_signs hl hn h
  have eq (t : G) (ht : t≠0) (he : L.p y=L.p t) :
      tile K L (gridA p) (x,y)=tile K L (gridA p) (x,t) := by
    by_cases hx : x=0
    · subst x
      rw [second_value K L _ h,second_value K L _ ht,he]
    rw [outer_value K L _ hx h,outer_value K L _ hx ht,he]
  refine ⟨(x,b),(x,c),by simp [hb],by simp [hc],?_,?_,?_,eq b hb eb,eq c hc ec⟩
  · exact fun he => h1 (congrArg Prod.snd he)
  · exact fun he => h2 (congrArg Prod.snd he)
  exact fun he => h3 (congrArg Prod.snd he)

lemma frequent_first (hk : alternating K.p) (hm : 6≤Fintype.card F)
    (L : Kernel G) (p : Point) {u : F × G} (h : u.1≠0) :
    Repeated (tile K L (gridA p)) u := by
  rcases u with ⟨x,y⟩
  obtain ⟨b,c,hb,hc,h1,h2,h3,eb,ec⟩ := three_signs hk hm h
  have eq (t : F) (ht : t≠0) (he : K.p x=K.p t) :
      tile K L (gridA p) (x,y)=tile K L (gridA p) (t,y) := by
    by_cases hy : y=0
    · subst y
      rw [first_value K L _ h,first_value K L _ ht,he]
    rw [outer_value K L _ h hy,outer_value K L _ ht hy,he]
  refine ⟨(b,y),(c,y),by simp [hb],by simp [hc],?_,?_,?_,eq b hb eb,eq c hc ec⟩
  · exact fun he => h1 (congrArg Prod.fst he)
  · exact fun he => h2 (congrArg Prod.fst he)
  exact fun he => h3 (congrArg Prod.fst he)

lemma Rival.fiber (h : Rival (sheet (tile K L (gridA p))) e)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hn : 6≤Fintype.card G) (x : Site (F × G)) :
    (other e x).1.2=x.1.2 := by
  by_contra g
  have hg : x.1≠(other e x).1 := fun he => g (congrArg Prod.snd he.symm)
  exact h.rare (palette_clear hk hl hs) hg (frequent_second hl hn K p (sub_ne_zero.mpr (Ne.symm g)))

theorem Rival.twins_large (h : Rival (sheet (tile K L (gridA p))) e)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hm : 6≤Fintype.card F) (hn : 6≤Fintype.card G) (x : Site (F × G)) :
    other e x=twin x := by
  apply same_site (h.pairing.other_free x).symm
  by_contra g
  have hg : x.1.1≠(other e x).1.1 := fun he => g (Prod.ext he (h.fiber hk hl hs hn x).symm)
  exact h.rare (palette_clear hk hl hs) g (frequent_first hk hm L p (sub_ne_zero.mpr hg))

end FHTransfer.Trades
#print axioms FHTransfer.Trades.frequent_second
#print axioms FHTransfer.Trades.frequent_first
#print axioms FHTransfer.Trades.Rival.fiber
#print axioms FHTransfer.Trades.Rival.twins_large
