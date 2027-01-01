import SSigns
import SGram

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

open FHTransfer.Validation.Example
open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}


lemma partner (hk : alternating K.p) (hl : alternating L.p) (p : Point) :
    joint K L (gridB p) (gridD p)=mate (tile K L (gridA p)) := by
  rw [joint,show gridD p=baseGrid 1 from rfl,tile_base]
  funext u
  rcases u with ⟨x,y⟩
  by_cases hx : x=0 <;> by_cases hy : y=0 <;>
    simp [mate,tile,tensor,series,gridB,gridA,delta,rest,odd_value K hk,odd_value L hl,hx,hy,
      K.zero,L.zero]
  all_goals ring

theorem realize_primitive (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (h : Separated (palette p)) (hu : UnitPairs p)
    (he : energy (Fintype.card F) (Fintype.card G) p=
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1))
    (hp : Nat.Prime (Fintype.card F)) (hq : Nat.Prime (Fintype.card G))
    (hs : 4≤Fintype.card F) (ht : 4≤Fintype.card G) (hd : Fintype.card F≠Fintype.card G) :
    Unblocked (F × G) := by
  have hh := tile_star K L (gridA p)
  have hw := square_rule K L he
  have hv := phase K L hk hl hu
  rw [partner hk hl p] at hw hv
  obtain ⟨u,v,hm⟩ := synthesize hh hw
  exact ⟨u,v,_,gram_etf hm (hollow K L p) (first_phase K L hk hl hu) hv,
    exact_gram hh (hollow K L p) hm,prime_palette hk hl h hp hq hs ht hd⟩

theorem order_994 : Unblocked (ZMod 7 × ZMod 71) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  letI : Fact (Nat.Prime 71) := ⟨by decide⟩
  obtain ⟨x,hx,h⟩ := in_box
  obtain ⟨K,hk⟩ := odd_field (F:=ZMod 7) (by rw [ZMod.card])
  obtain ⟨L,hl⟩ := odd_field (F:=ZMod 71) (by rw [ZMod.card])
  apply realize_primitive hk hl (separated hx h) (valid_pairs h)
  · simpa only [ZMod.card,Nat.cast_ofNat] using relation h
  all_goals simp only [ZMod.card]
  all_goals decide

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.partner
#print axioms FHTransfer.Obstruction.realize_primitive
#print axioms FHTransfer.Obstruction.order_994
