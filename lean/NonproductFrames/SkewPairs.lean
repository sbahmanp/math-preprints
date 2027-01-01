import AllAxes
import Uniform
import Direct

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The signed Gram has no switched common off-diagonal block, for the same
two group translates obtained by the nine-term synthesis. -/
def Built (K : Kernel F) (L : Kernel G) (p : Point) : Prop :=
  let d := Fintype.card F*Fintype.card G
  let u := Direct.u K L p
  let v := Direct.v K L p
  let B := twoSheet (tile K L (gridA p))
  let M := synthesis u v
  ETF (synth u v) ∧ ExactGram u v B ∧ Conference B ∧ NoTemplate B ∧ ¬HasProduct B ∧
  Fintype.card (F × G)=d ∧ Fintype.card (Site (F × G))=2*d ∧
  M*Mᴴ=(2:ℂ) • (1:Matrix (F × G) (F × G) ℂ) ∧
  Mᴴ*M=1+(Real.sqrt (2*(d:ℝ)-1):ℂ)⁻¹ • B ∧
  B*B=((2:ℂ)*(d:ℂ)-1) • (1:Matrix (Site (F × G)) (Site (F × G)) ℂ) ∧
  ∀ i j, i≠j → ‖ip (synth u v i) (synth u v j)‖=1/Real.sqrt (2*(d:ℝ)-1)

theorem build [Nontrivial F] [Nontrivial G] {K : Kernel F} {L : Kernel G}
    (hk : alternating K.p) (hl : alternating L.p) (ho : ¬2∣Fintype.card (F × G))
    {p : Point} (hu : UnitPairs p) (he : balances (Fintype.card F) (Fintype.card G) p=0)
    (hs : Separated (palette p)) : Built K L p := by
  have hh := (Direct.direct_frame hk hl hu).mpr he
  have hp := every_palette hk hl hs ho
  have ha : Painted (tile K L (gridA p)) (palette p) := by
    intro u hu'
    obtain ⟨i,hi,_⟩ := colors hk hl p u hu'
    exact ⟨i,hi⟩
  have hc := conference_of_gram hh.1 hh.2
  have ht := full_obstruction (ha.clear (tile_star K L _) hs) hc hp
  have hn : Fintype.card (Site (F × G))=2*(Fintype.card F*Fintype.card G) := by
    simp only [Site,Fintype.card_prod,Fintype.card_bool,mul_comm _ 2]
  refine ⟨hh.1,hh.2,hc,ht,hp.excludes_product,Fintype.card_prod _ _,hn,operator hh.1,?_,?_,?_⟩
  · have h := exact_matrix hh.2
    rw [FHTransfer.scale,Fintype.card_prod] at h
    exact h
  · have h := hc.square
    rw [hn,Nat.cast_mul,Nat.cast_ofNat] at h
    exact h
  intro i j hij
  rw [hh.1.equal i j hij,FHTransfer.scale,Fintype.card_prod]

/-- One common choice of phases works for every pair of alternating kernels
of these orders. No distinctness, coprimality or field assumption. -/
theorem composition :
    ∃ N : ℕ, ∀ m n : ℕ, m%4=3 → n%4=3 → m≤n → N<n → ∃ p : Point,
    UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) ∧
    ∀ (F G : Type) [AddCommGroup F] [Fintype F] [DecidableEq F]
      [AddCommGroup G] [Fintype G] [DecidableEq G]
      (K : Kernel F) (L : Kernel G), Fintype.card F=m → Fintype.card G=n →
      alternating K.p → alternating L.p → Built K L p := by
  obtain ⟨N,h⟩ := uniform_balances
  refine ⟨N,?_⟩
  intro m n hm hn he hN
  obtain ⟨p,hu,hb,hs⟩ := h m n (by omega) he hN
  refine ⟨p,hu,hb,hs,?_⟩
  intro P Q _ _ _ _ _ _ K L hp hq hk hl
  haveI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ho : ¬2∣Fintype.card (P × Q) := by
    rw [Fintype.card_prod,hp,hq,Nat.prime_two.dvd_mul]
    omega
  exact build hk hl ho hu (by rwa [hp,hq]) hs

theorem fields :
    ∃ N : ℕ, ∀ (P Q : Type) [Field P] [Fintype P] [DecidableEq P]
      [Field Q] [Fintype Q] [DecidableEq Q],
      Fintype.card P%4=3 → Fintype.card Q%4=3 →
      Fintype.card P≤Fintype.card Q → N<Fintype.card Q →
      ∃ (p : Point) (K : Kernel P) (L : Kernel Q),
      UnitPairs p ∧ balances (Fintype.card P) (Fintype.card Q) p=0 ∧ Separated (palette p) ∧
      K.p=chi (F:=P) I ∧ L.p=chi (F:=Q) I ∧ Built K L p := by
  obtain ⟨N,h⟩ := composition
  refine ⟨N,?_⟩
  intro P Q _ _ _ _ _ _ hm hn he hN
  obtain ⟨p,hu,hb,hs,hf⟩ := h _ _ hm hn he hN
  obtain ⟨K,eqk,hk⟩ := named_field (F:=P) hm
  obtain ⟨L,eql,hl⟩ := named_field (F:=Q) hn
  exact ⟨p,K,L,hu,hb,hs,eqk,eql,hf _ _ K L rfl rfl hk hl⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.build
#print axioms FHTransfer.Family.composition
#print axioms FHTransfer.Family.fields
