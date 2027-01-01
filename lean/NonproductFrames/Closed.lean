import Main
import TwoCriterion
import FourEquations
import CertifiedRoot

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

theorem no_template_from_phases {K : Kernel F} {L : Kernel G} (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (h : Separated (palette p)) (hu : UnitPairs p)
    (he : energy (Fintype.card F) (Fintype.card G) p=
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1))
    (hp : Nat.Prime (Fintype.card F)) (hq : Nat.Prime (Fintype.card G))
    (hs : 4≤Fintype.card F) (ht : 4≤Fintype.card G) (hd : Fintype.card F≠Fintype.card G) :
    Realized (twoSheet (tile K L (gridA p))) ∧ NoTemplate (twoSheet (tile K L (gridA p))) := by
  have hr := from_phases hk hl h hu he hp hq hs ht hd
  refine ⟨hr,?_⟩
  obtain ⟨_,_,_,_,hc,htp,_⟩ := hr
  have hcol : Painted (tile K L (gridA p)) (palette p) := by
    intro u hu
    obtain ⟨i,hi,_⟩ := colors hk hl p u hu
    exact ⟨i,hi⟩
  exact full_obstruction (hcol.clear (tile_star K L (gridA p)) h) hc htp

theorem template_free_of_balances {K : Kernel F} {L : Kernel G} (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (h : Separated (palette p)) (hu : UnitPairs p)
    (he : balances (Fintype.card F) (Fintype.card G) p=0)
    (hp : Nat.Prime (Fintype.card F)) (hq : Nat.Prime (Fintype.card G))
    (hs : 4≤Fintype.card F) (ht : 4≤Fintype.card G) (hd : Fintype.card F≠Fintype.card G) :
    Realized (twoSheet (tile K L (gridA p))) ∧ NoTemplate (twoSheet (tile K L (gridA p))) := by
  exact no_template_from_phases hk hl h hu (balances_suffice hu he) hp hq hs ht hd

theorem concrete_balances {p : Point} (h : polynomial p=0) : balances 7 71 p=0 := by
  funext i
  have h0 := congrFun h 4
  have h1 := congrFun h 5
  have h2 := congrFun h 6
  have h3 := congrFun h 7
  fin_cases i <;> norm_num [balances,polynomial] at h0 h1 h2 h3 ⊢
  all_goals assumption

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem exact_template_free {K : Kernel Left} {L : Kernel Right}
    (hk : alternating K.p) (hl : alternating L.p)
    {θ : Fin 8 → ℝ} (ht : ‖θ‖≤1) (he : polynomial (point θ)=0) :
    NoTemplate (pullGram crt (twoSheet (tile K L (gridA (point θ))))) := by
  have hr := template_free_of_balances hk hl (separated ht he) (valid_pairs he)
    (by simpa only [Left,Right,ZMod.card,Nat.cast_ofNat] using concrete_balances he)
    (by simp only [Left,ZMod.card]; decide)
    (by simp only [Right,ZMod.card]; decide)
    (by simp only [Left,ZMod.card]; decide)
    (by simp only [Right,ZMod.card]; decide)
    (by simp only [Left,Right,ZMod.card]; decide)
  exact hr.2.relabel (sites crt)

/-- Pinned characters, certified polynomial root, exact cyclic Gram and universal template exclusion. -/
theorem certified_994 :
    ∃ (θ : Fin 8 → ℝ) (K : Kernel Left) (L : Kernel Right)
      (u v : Cycle → ℂ) (B : Matrix (Site Cycle) (Site Cycle) ℂ),
      ‖θ‖≤1 ∧ polynomial (point θ)=0 ∧
      (∀ w, ‖w‖≤1 → polynomial (point w)=0 → w=θ) ∧ balances 7 71 (point θ)=0 ∧
      K.p=chi (F:=Left) I ∧ L.p=chi (F:=Right) I ∧
      B=pullGram crt (twoSheet (tile K L (gridA (point θ)))) ∧
      ETF (synth u v) ∧ ExactGram u v B ∧ Conference B ∧
      NoTemplate B ∧ ¬HasProduct B ∧ B*B=(993:ℂ) • (1:Matrix (Site Cycle) (Site Cycle) ℂ) ∧
      Fintype.card Cycle=497 ∧ Fintype.card (Cycle ⊕ Cycle)=994 ∧
      ∀ s t, s≠t → ‖ip (synth u v s) (synth u v t)‖=1/Real.sqrt 993 := by
  obtain ⟨θ,⟨ht,he⟩,hu⟩ := unique_in_box
  obtain ⟨K,eqk,hk⟩ := named_field (F:=Left) (by rw [ZMod.card])
  obtain ⟨L,eql,hl⟩ := named_field (F:=Right) (by rw [ZMod.card])
  obtain ⟨u,v,hf,hg,hc,_,hp⟩ := every_in_box hk hl ht he
  obtain ⟨hd,hn,hm,hs⟩ := counts
  refine ⟨θ,K,L,u,v,_,ht,he,fun w hw hp => hu w ⟨hw,hp⟩,
    concrete_balances he,eqk,eql,rfl,hf,hg,hc,exact_template_free hk hl ht he,hp,?_,
    hd,hm,?_⟩
  · have hx := hc.square
    rw [hn] at hx
    rw [show ((994:ℕ):ℂ)-1=993 by norm_num] at hx
    exact hx
  intro s t h
  rw [hf.equal s t h,hs]

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.no_template_from_phases
#print axioms FHTransfer.Obstruction.template_free_of_balances
#print axioms FHTransfer.Obstruction.concrete_balances
#print axioms FHTransfer.Obstruction.exact_template_free
#print axioms FHTransfer.Obstruction.certified_994
