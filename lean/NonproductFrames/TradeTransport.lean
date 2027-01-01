import TradeGap

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} {m : Equiv.Perm (Site T)}

def other (m : Equiv.Perm (Site T)) (x : Site T) : Site T := m (twin (m x))

lemma Pairing.map_other (hp : Pairing m) (x : Site T) :
    m (other m x)=twin (m x) := hp.back _

lemma Pairing.other_back (hp : Pairing m) (x : Site T) : other m (other m x)=x := by
  rw [other,hp.map_other,twin_involutive,hp.back]

lemma Pairing.other_free (hp : Pairing m) (x : Site T) : other m x≠x := by
  intro h
  exact twin_ne_self (m x) ((hp.map_other x).symm.trans (congrArg m h))

lemma Pairing.edge_twin (_hp : Pairing m) {x : Site T}
    (h : x.1≠(other m x).1) : Edge m x (twin x) := by
  refine ⟨(twin_ne_self x).symm,?_⟩
  intro g
  have he : other m x=twin x := by rw [other,←g,twin_involutive,←g]
  exact h (by rw [he];rfl)

lemma Pairing.image_gap (hp : Pairing m) {x : Site T}
    (h : x.1≠(other m x).1) : (m x).1≠(m (twin x)).1 := by
  intro g
  have he := same_site (m.injective.ne (twin_ne_self x).symm) g
  exact h (by rw [other,←he,hp.back];rfl)

variable {X : Site T → Site T → ℂ}

structure Rival (X : Site T → Site T → ℂ) (m : Equiv.Perm (Site T)) : Prop where
  pairing : Pairing m
  reverse : Reverses X m
  gap : ∀ x y, Edge m x y → tri X x y (m x)≠tri X x y (m y)

lemma Matching.rival [Fintype T] [DecidableEq T] {B C : Matrix (Site T) (Site T) ℂ}
    (h : Matching B C m) (hb : Conference B) (hc : Conference C) : Rival B m :=
  ⟨⟨h.back,h.free⟩,h.reverses hb hc,fun _ _ => h.gap hb hc⟩

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : G → ℂ}
    {e : Equiv.Perm (Site G)}

lemma Rival.defect (h : Rival (sheet A) e) (ha : Clear A) {x z : Site G}
    (hx : x.1≠(other e x).1) (hz : x.1≠z.1)
    (he : linked (sheet A) x (other e x)=linked (sheet A) x z) :
    z=other e x ∨ z=e x ∨ z=e (twin x) := by
  have hp := h.pairing
  have hr (w : Site G) (hw : x.1≠w.1) (h1 : w≠e x) (h2 : w≠e (twin x)) :
      linked (sheet A) x w= -tri (sheet A) (e x) (e (twin x)) (e w) :=
    h.reverse _ _ _ (hp.edge_twin hx)
      ⟨fun a => hw (congrArg Prod.fst a),h1⟩
      ⟨fun a => hw (show (twin x).1=w.1 from congrArg Prod.fst a),h2⟩
  have hg := hp.image_gap hx
  have g1 : other e x≠e x := fun a => (hp.edge_twin hx).2
    (by have q := e.injective a;rw [←twin_involutive (e x),q])
  have g2 : other e x≠e (twin x) := by
    intro a
    have he' := e.injective a
    have a' : e x=x := by rw [←twin_involutive (e x),he',twin_involutive]
    exact hp.free x a'
  by_cases b : z=e x
  · exact Or.inr (Or.inl b)
  by_cases c : z=e (twin x)
  · exact Or.inr (Or.inr c)
  rw [hr _ hx g1 g2,hr _ hz b c,hp.map_other,neg_inj] at he
  have a1 : e x≠e z := e.injective.ne (fun a => hz (congrArg Prod.fst a))
  have a2 : e (twin x)≠e z :=
    e.injective.ne (fun a => hz (show (twin x).1=z.1 from congrArg Prod.fst a))
  exact Or.inl (e.injective ((exceptional ha hg a1 a2 he).trans (hp.map_other x).symm))

lemma Rival.at_most_two (h : Rival (sheet A) e) (ha : Clear A) {x z w : Site G}
    (hx : x.1≠(other e x).1) (hz : x.1≠z.1) (hw : x.1≠w.1)
    (h1 : other e x≠z) (h2 : other e x≠w) (h3 : z≠w)
    (a : linked (sheet A) x (other e x)=linked (sheet A) x z)
    (b : linked (sheet A) x (other e x)=linked (sheet A) x w) : False := by
  have hgap := h.gap _ _ (h.pairing.edge_twin hx)
  have eq := a.symm.trans b
  rcases h.defect ha hx hz a with rfl|rfl|rfl
  · exact h1 rfl
  · rcases h.defect ha hx hw b with rfl|rfl|rfl
    · exact h2 rfl
    · exact h3 rfl
    exact hgap eq
  rcases h.defect ha hx hw b with rfl|rfl|rfl
  · exact h2 rfl
  · exact hgap eq.symm
  exact h3 rfl

end FHTransfer.Trades
#print axioms FHTransfer.Trades.Pairing.map_other
#print axioms FHTransfer.Trades.Pairing.other_back
#print axioms FHTransfer.Trades.Pairing.other_free
#print axioms FHTransfer.Trades.Pairing.edge_twin
#print axioms FHTransfer.Trades.Pairing.image_gap
#print axioms FHTransfer.Trades.Matching.rival
#print axioms FHTransfer.Trades.Rival.defect
#print axioms FHTransfer.Trades.Rival.at_most_two
