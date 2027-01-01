import TradeFamily
import Powers
import Family

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
open FHTransfer.Family

def RigidInputs (m n : ℕ) (p : Point) :=
  ∃ (U V : Type) (_ : Field U) (_ : Field V) (_ : Fintype U) (_ : Fintype V)
    (_ : DecidableEq U) (_ : DecidableEq V) (K : Kernel U) (L : Kernel V),
    Fintype.card U=m ∧ Fintype.card V=n ∧
    K.p=chi (F:=U) I ∧ L.p=chi (F:=V) I ∧ Built K L p ∧
    UniqueNeighbor (twoSheet (tile K L (gridA p)))

lemma fields_of_point {m n : ℕ} (mp : IsPrimePow m) (np : IsPrimePow n)
    (hm : m%4=3) (hn : n%4=3) (h : 6≤n)
    {p : Point} (hu : UnitPairs p) (hb : balances m n p=0) (hs : Separated (palette p)) :
    RigidInputs m n p := by
  obtain ⟨U,fU,tU,dU,hU⟩ := realize mp
  obtain ⟨V,fV,tV,dV,hV⟩ := realize np
  obtain ⟨K,eqk,hk⟩ := named_field (F:=U) (by rwa [hU])
  obtain ⟨L,eql,hl⟩ := named_field (F:=V) (by rwa [hV])
  have ho : ¬2∣Fintype.card (U × V) := by
    rw [Fintype.card_prod,hU,hV,Nat.prime_two.dvd_mul];omega
  have hd := build hk hl ho hu (by rwa [hU,hV]) hs
  exact ⟨U,V,fU,fV,tU,tV,dU,dV,K,L,hU,hV,eqk,eql,hd,
    unique_neighbor hk hl hs (by omega) (by omega) hd.2.2.1⟩

theorem power_nearest :
    ∃ N : ℕ, ∀ m n : ℕ, IsPrimePow m → IsPrimePow n → m%4=3 → n%4=3 → m≤n → N<n →
    ∃ p : Point, UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) ∧ RigidInputs m n p := by
  obtain ⟨N,h⟩ := uniform_balances
  refine ⟨max N 5,?_⟩
  intro m n mp np hm hn he hN
  obtain ⟨p,hu,hb,hs⟩ := h m n (by omega) he (by omega)
  exact ⟨p,hu,hb,hs,fields_of_point mp np hm hn (by omega) hu hb hs⟩

theorem nearest_497 :
    ∃ p : Point, UnitPairs p ∧ balances 7 71 p=0 ∧ Separated (palette p) ∧ RigidInputs 7 71 p := by
  obtain ⟨θ,⟨ht,he⟩,_⟩ := unique_in_box
  have mp := (show Nat.Prime 7 by decide).isPrimePow
  have np := (show Nat.Prime 71 by decide).isPrimePow
  have hf := fields_of_point mp np (by decide) (by decide) (by decide) (valid_pairs he)
    (by simpa using concrete_balances he) (separated ht he)
  exact ⟨_,valid_pairs he,concrete_balances he,separated ht he,hf⟩

end FHTransfer.Trades
#print axioms FHTransfer.Trades.fields_of_point
#print axioms FHTransfer.Trades.power_nearest
#print axioms FHTransfer.Trades.nearest_497
