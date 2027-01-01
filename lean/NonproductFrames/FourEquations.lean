import Balances
import EnergyConverse

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point}

lemma identify_energy (hk : alternating K.p) (hl : alternating L.p) (p : Point) :
    tile K L (energy (Fintype.card F) (Fintype.card G) p)=
      selfSquare (tile K L (gridA p))+corr (mate (tile K L (gridA p))) := by
  rw [←partner hk hl,square_joint,←add_assoc,selfSquare,selfSquare,selfSquare,
    ←tile_prod,←tile_prod,←tile_prod,←tile_add,←tile_add]
  rfl

theorem four_balance_criterion [Nontrivial F] [Nontrivial G]
    (hk : alternating K.p) (hl : alternating L.p) (hu : UnitPairs p) :
    Conference (twoSheet (tile K L (gridA p))) ↔ balances (Fintype.card F) (Fintype.card G) p=0 := by
  rw [←energy_iff_conference (tile_star K L _) (hollow K L p) (first_phase K L hk hl hu)]
  constructor
  · intro h
    rw [←identify_energy hk hl p,expand_balances _ _ hu] at h
    apply tile_identifies (K:=K) (L:=L) (r:=2*(Fintype.card F:ℝ)*Fintype.card G-1) hk
    rw [h,tile_base,Fintype.card_prod]
    push_cast
    rw [mul_assoc]
  intro h
  rw [←partner hk hl]
  exact square_rule K L (balances_suffice hu h)

theorem four_balance_frame [Nontrivial F] [Nontrivial G]
    (hk : alternating K.p) (hl : alternating L.p) (hu : UnitPairs p) :
    (∃ u v, ETF (synth u v) ∧ ExactGram u v (twoSheet (tile K L (gridA p)))) ↔
      balances (Fintype.card F) (Fintype.card G) p=0 := by
  rw [←four_balance_criterion hk hl hu]
  constructor
  · rintro ⟨u,v,hf,hg⟩
    exact conference_of_gram hf hg
  intro hc
  exact energy_realization (tile_star K L _) (hollow K L p) (first_phase K L hk hl hu)
    (conference_energy (tile_star K L _) (hollow K L p) hc)

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.identify_energy
#print axioms FHTransfer.Obstruction.four_balance_criterion
#print axioms FHTransfer.Obstruction.four_balance_frame
