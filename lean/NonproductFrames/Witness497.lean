import SWitness
import Characters
import Transport

open Matrix Complex Filter Topology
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

def twoSheet (a : G → ℂ) : Matrix (Site G) (Site G) ℂ := Matrix.of (sheet a)

def Realized (B : Matrix (Site G) (Site G) ℂ) : Prop :=
  ∃ u v : G → ℂ, ETF (synth u v) ∧ ExactGram u v B ∧ Conference B ∧ Primitive B ∧ ¬HasProduct B

theorem from_phases {K : Kernel F} {L : Kernel G} (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (h : Separated (palette p)) (hu : UnitPairs p)
    (he : energy (Fintype.card F) (Fintype.card G) p=
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1))
    (hp : Nat.Prime (Fintype.card F)) (hq : Nat.Prime (Fintype.card G))
    (hs : 4≤Fintype.card F) (ht : 4≤Fintype.card G) (hd : Fintype.card F≠Fintype.card G) :
    Realized (twoSheet (tile K L (gridA p))) := by
  have hh := tile_star K L (gridA p)
  have hw := square_rule K L he
  have hv := phase K L hk hl hu
  rw [partner hk hl p] at hw hv
  obtain ⟨u,v,hm⟩ := synthesize hh hw
  have hf := gram_etf hm (hollow K L p) (first_phase K L hk hl hu) hv
  have hg : ExactGram u v (twoSheet (tile K L (gridA p))) := exact_gram hh (hollow K L p) hm
  have hx := prime_palette hk hl h hp hq hs ht hd
  exact ⟨u,v,hf,hg,conference_of_gram hf hg,hx,hx.excludes_product⟩

theorem Realized.transfer (e : F ≃+ G) {B : Matrix (Site G) (Site G) ℂ}
    (hh : Realized B) : Realized (pullGram e B) := by
  obtain ⟨u,v,hf,hg,_,hp,_⟩ := hh
  obtain ⟨he,hq,hr⟩ := transport e hf hg hp
  exact ⟨_,_,he,hq,conference_of_gram he hq,hr,hr.excludes_product⟩

abbrev Cycle := ZMod 497
abbrev Left := ZMod 7
abbrev Right := ZMod 71
def crt : Cycle ≃+ Left × Right :=
  (ZMod.chineseRemainder (show Nat.Coprime 7 71 by decide)).toAddEquiv

lemma counts : Fintype.card Cycle=497 ∧ Fintype.card (Site Cycle)=994 ∧
    Fintype.card (Cycle ⊕ Cycle)=994 ∧ FHTransfer.scale Cycle=Real.sqrt 993 := by
  norm_num [FHTransfer.scale,Site,Cycle,ZMod.card,Fintype.card_sum,Fintype.card_prod]

/-- All solutions in the certified box and the prescribed two characters give the stated matrix. -/
theorem every_in_box {K : Kernel Left} {L : Kernel Right}
    (hk : alternating K.p) (hl : alternating L.p)
    {θ : Fin 8 → ℝ} (ht : ‖θ‖≤1) (he : polynomial (point θ)=0) :
    Realized (pullGram crt (twoSheet (tile K L (gridA (point θ))))) := by
  apply Realized.transfer
  apply from_phases hk hl (separated ht he) (valid_pairs he)
  · simpa only [Left,Right,ZMod.card,Nat.cast_ofNat] using relation he
  all_goals simp only [Left,Right,ZMod.card]
  all_goals decide

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem concrete_994 :
    ∃ (θ : Fin 8 → ℝ) (K : Kernel Left) (L : Kernel Right),
      ‖θ‖≤1 ∧ polynomial (point θ)=0 ∧
      K.p=chi (F:=Left) I ∧ L.p=chi (F:=Right) I ∧
      Realized (pullGram crt (twoSheet (tile K L (gridA (point θ))))) := by
  obtain ⟨θ,ht,he⟩ := in_box
  obtain ⟨K,eqk,hk⟩ := named_field (F:=Left) (by rw [ZMod.card])
  obtain ⟨L,eql,hl⟩ := named_field (F:=Right) (by rw [ZMod.card])
  exact ⟨θ,K,L,ht,he,eqk,eql,every_in_box hk hl ht he⟩

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.from_phases
#print axioms FHTransfer.Obstruction.Realized.transfer
#print axioms FHTransfer.Obstruction.counts
#print axioms FHTransfer.Obstruction.every_in_box
#print axioms FHTransfer.Obstruction.concrete_994
