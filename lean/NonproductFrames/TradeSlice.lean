import TradePairProduct

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {F G : Type} {e : Equiv.Perm (Site (F × G))}

/-- The transported matching stays within each fibre over G. -/
def Within (e : Equiv.Perm (Site (F × G))) :=
  ∀ z, (other e z).1.2=z.1.2

def sliceAt (c : G) (x : F × Bool) : Site (F × G) := ((x.1,c),x.2)

def drop (x : Site (F × G)) : F × Bool := (x.1.1,x.2)

def slicePerm (e : Equiv.Perm (Site (F × G))) (c : G) (x : F × Bool) :=
  drop (other e (sliceAt c x))

lemma Within.lift (h : Within e) (c : G) (x : F × Bool) :
    sliceAt c (slicePerm e c x)=other e (sliceAt c x) :=
  Prod.ext (Prod.ext rfl (h (sliceAt c x)).symm) rfl

lemma Within.back (h : Within e) (hp : Pairing e) (c : G) (x : F × Bool) :
    slicePerm e c (slicePerm e c x)=x := by
  change drop (other e (sliceAt c (slicePerm e c x)))=x
  rw [h.lift,hp.other_back]
  rfl

lemma Within.free (h : Within e) (hp : Pairing e) (c : G) (x : F × Bool) :
    slicePerm e c x≠x := by
  intro he
  exact hp.other_free _ ((h.lift c x).symm.trans (congrArg (sliceAt c) he))

lemma Within.crosses [Fintype F] (h : Within e) (hp : Pairing e)
    (hm : Fintype.card F=3) (c : G) :
    ∃ x : F × Bool, (other e (sliceAt c x)).2≠x.2 := by
  by_contra! he
  let f (i : F) := (slicePerm e c (i,false)).1
  have hf (i : F) : slicePerm e c (i,false)=(f i,false) := Prod.ext rfl (he (i,false))
  have hf' (i : F) : f (f i)=i := by
    have g := h.back hp c (i,false)
    rw [hf,hf] at g
    exact congrArg Prod.fst g
  have hn (i : F) : f i≠i := by
    intro hh
    exact h.free hp c (i,false) (by rw [hf,hh])
  have hq : (∏ _i : F, (-1:ℂ))=1 :=
    Finset.prod_involution (fun i _ => f i) (fun _ _ => by simp)
      (fun i _ _ => hn i) (fun _ _ => Finset.mem_univ _) (fun i _ => hf' i)
  norm_num [hm] at hq

variable {X : Site (F × G) → Site (F × G) → ℂ}

lemma Rival.slice_product (h : Rival X e) (hu : Phase X) (hc : Coherent X)
    (hf : Within e) {x : Site (F × G)} (hx : x.1≠(other e x).1)
    {c : G} (a : x.1.2≠c) (b : (e x).1.2≠c) (z : F × Bool) :
    tri X x (other e x) (sliceAt c z)*tri X x (other e x) (sliceAt c (slicePerm e c z))=1 := by
  have ne (u v : Site (F × G)) (g : u.1.2≠v.1.2) : u≠v :=
    fun p => g (congrArg (fun t : Site (F × G) => t.1.2) p)
  have he : Edge e x (other e x) := by
    refine ⟨fun g => hx (congrArg Prod.fst g),?_⟩
    intro g
    exact (h.pairing.edge_twin hx).2 (by
      have hh := e.injective g
      rw [←twin_involutive (e x),hh])
  have edges (w : Site (F × G)) (g : w.1.2=c) : Edge e x w ∧ Edge e (other e x) w := by
    have ht : (e (other e x)).1.2=(e x).1.2 := by rw [h.pairing.map_other];rfl
    exact ⟨⟨ne _ _ (by rwa [g]),(ne _ _ (by rwa [g])).symm⟩,
      ne _ _ (by rwa [g,hf x]),(ne _ _ (by rwa [g,ht])).symm⟩
  obtain ⟨h1,h2⟩ := edges (sliceAt c z) rfl
  obtain ⟨h3,h4⟩ := edges (other e (sliceAt c z)) (hf _)
  rw [hf.lift]
  apply h.transported_product hu hc he h1 h2 h3 h4
  intro hg
  have eq := same_site (e.injective.ne h1.1) hg
  rw [←h.pairing.map_other] at eq
  exact h2.1 (e.injective eq.symm)

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Within.lift
#print axioms FHTransfer.Trades.Within.back
#print axioms FHTransfer.Trades.Within.free
#print axioms FHTransfer.Trades.Within.crosses
#print axioms FHTransfer.Trades.Rival.slice_product
