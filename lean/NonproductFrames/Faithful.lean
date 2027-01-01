import Peak

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example


open FHTransfer.Family

/-- One set of phases works for every pair of inputs and reflects
isomorphism. This applies to families of any cardinality. -/
theorem faithful :
    ∃ N : ℕ, ∀ m n : ℕ, m%4=3 → n%4=3 → 7≤m → m≤n → N<n → ∃ p : Point,
    UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) ∧
    ∀ (F G : Type) [AddCommGroup F] [Fintype F] [DecidableEq F]
      [AddCommGroup G] [Fintype G] [DecidableEq G]
      (K : Kernel F) (L : Kernel G), Fintype.card F=m → Fintype.card G=n →
      alternating K.p → alternating L.p → Built K L p ∧
      ∀ (P Q : Type) [AddCommGroup P] [Fintype P] [DecidableEq P]
        [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
        (U : Kernel P) (V : Kernel Q), alternating U.p → alternating V.p →
        (Congruent (sheet (tile K L (gridA p))) (sheet (tile U V (gridA p))) ↔
        (∃ g : F ≃ P, Carries K U g) ∧ (∃ k : G ≃ Q, Carries L V k)) := by
  obtain ⟨N,h⟩ := composition
  refine ⟨N,?_⟩
  intro m n hm hn h7 hmn hN
  obtain ⟨p,hu,he,hs,hp⟩ := h _ _ hm hn hmn hN
  refine ⟨p,hu,he,hs,?_⟩
  intro F G _ _ _ _ _ _ K L hF hG hk hl
  refine ⟨hp _ _ K L hF hG hk hl,?_⟩
  intro P Q _ _ _ _ _ _ U V hU hV
  exact recognize hk hl hU hV hs (by omega) (by omega)

/-- The conclusion for an arbitrary family of pairwise non-isomorphic
right inputs, with one fixed left input. -/
theorem indexed :
    ∃ N : ℕ, ∀ (F G J : Type) [AddCommGroup F] [Fintype F] [DecidableEq F]
        [AddCommGroup G] [Fintype G] [DecidableEq G]
        (K : Kernel F) (L : J → Kernel G),
      Fintype.card F%4=3 → Fintype.card G%4=3 → 7≤Fintype.card F →
      Fintype.card F≤Fintype.card G → N<Fintype.card G →
      alternating K.p → (∀ j, alternating (L j).p) →
      (∀ i j, (∃ g : G ≃ G, Carries (L i) (L j) g) → i=j) → ∃ p : Point,
      (∀ i, Built K (L i) p) ∧
      ∀ i j, Congruent (sheet (tile K (L i) (gridA p))) (sheet (tile K (L j) (gridA p))) → i=j := by
  obtain ⟨N,h⟩ := faithful
  refine ⟨N,?_⟩
  intro F G J _ _ _ _ _ _ K L hm hn h7 hmn hN hk hl hi
  obtain ⟨p,_,_,_,ht⟩ := h _ _ hm hn h7 hmn hN
  have tt (i : J) := ht F G K (L i) rfl rfl hk (hl i)
  refine ⟨p,fun i => (tt i).1,?_⟩
  intro i j hc
  exact hi i j (((tt i).2 F G K (L j) hk (hl j)).mp hc).2

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.faithful
#print axioms FHTransfer.Recognition.indexed
