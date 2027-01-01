import SkewPairs
import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.GaloisField

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example

lemma realize {m : ℕ} (hm : IsPrimePow m) :
    ∃ (P : Type) (_ : Field P) (_ : Fintype P) (_ : DecidableEq P),
      Fintype.card P=m := by
  classical
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hm
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  refine ⟨GaloisField p k,inferInstance,inferInstance,inferInstance,?_⟩
  rw [←Nat.card_eq_fintype_card,GaloisField.card p k hk.ne']

/-- An unconditional parameter statement, including equal primes, equal powers,
and powers of the same prime with different exponents. -/
theorem prime_powers :
    ∃ N : ℕ, ∀ m n : ℕ, IsPrimePow m → IsPrimePow n → m%4=3 → n%4=3 → m≤n → N<n →
      ∃ (P Q : Type) (_ : Field P) (_ : Field Q) (_ : Fintype P) (_ : Fintype Q)
        (_ : DecidableEq P) (_ : DecidableEq Q) (p : Point) (K : Kernel P) (L : Kernel Q),
      Fintype.card P=m ∧ Fintype.card Q=n ∧
      UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) ∧
      K.p=chi (F:=P) I ∧ L.p=chi (F:=Q) I ∧ Built K L p := by
  obtain ⟨N,h⟩ := fields
  refine ⟨N,?_⟩
  intro m n mp np hm hn he hN
  obtain ⟨P,fP,tP,dP,hp⟩ := realize mp
  obtain ⟨Q,fQ,tQ,dQ,hq⟩ := realize np
  obtain ⟨p,K,L,hu,hb,hs,eqk,eql,hf⟩ := h P Q (by rwa [hp]) (by rwa [hq])
    (by rwa [hp,hq]) (by rwa [hq])
  rw [hp,hq] at hb
  exact ⟨P,Q,fP,fQ,tP,tQ,dP,dQ,p,K,L,hp,hq,hu,hb,hs,eqk,eql,hf⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.realize
#print axioms FHTransfer.Family.prime_powers
