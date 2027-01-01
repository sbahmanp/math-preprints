import Normalize

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 650000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
variable {P Q : Type} [AddCommGroup P] [Fintype P] [DecidableEq P]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {U : Kernel P} {V : Kernel Q}
variable {m n : ℕ} {p : Ind → Point}

lemma Classification.sep (hc : Classification m n p) (i : Ind) :
    Separated (palette (p i)) := (hc.good i).2.2.1.separated (hc.good i).1.1

lemma Classification.built (hc : Classification m n p)
    (hm : m%4=3) (hn : n%4=3)
    (hf : Fintype.card F=m) (hg : Fintype.card G=n)
    (hk : alternating K.p) (hl : alternating L.p) (i : Ind) : Built K L (p i) := by
  haveI : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ho : ¬2∣Fintype.card (F × G) := by
    rw [Fintype.card_prod,hf,hg,Nat.prime_two.dvd_mul]
    omega
  exact build hk hl ho (hc.good i).1.1 (by rw [hf,hg];exact (hc.good i).1.2) (hc.sep i)

theorem Classification.switch_iff [Nontrivial P] (hc : Classification m n p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p)
    (i j : Ind) :
    Congruent (sig K L (p i)) (sig U V (p j)) ↔
      i=j ∧ (∃ g : F ≃ P, Carries K U g) ∧ (∃ k : G ≃ Q, Carries L V k) := by
  constructor
  · intro he
    have h := measure hk hl hu hv hm hn (hc.good i).1.1 (hc.good j).1.1
      (hc.good i).2.2.2 (hc.good j).2.2.2 (hc.sep j) he
    have hij := hc.apart h
    subst j
    exact ⟨rfl,(recognize hk hl hu hv (hc.sep i) hm hn).mp he⟩
  rintro ⟨rfl,h⟩
  exact (recognize hk hl hu hv (hc.sep i) hm hn).mpr h

theorem Classification.represents (hc : Classification m n p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    {q : Point} (he : Solution m n q) : ∃! i, Congruent (sig K L q) (sig K L (p i)) := by
  obtain ⟨x,hx,hs,hg⟩ := normalize hk hl he
  obtain ⟨i,rfl⟩ := hc.full x hx hs
  haveI : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨i,hg,?_⟩
  intro j hj
  exact ((hc.switch_iff hm hn hk hl hk hl j i).mp (hj.symm.trans hg)).1

end FHTransfer.Branches
#print axioms FHTransfer.Branches.Classification.sep
#print axioms FHTransfer.Branches.Classification.built
#print axioms FHTransfer.Branches.Classification.switch_iff
#print axioms FHTransfer.Branches.Classification.represents
