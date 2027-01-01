import Powers
import ProductAudit

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example

/-- The two generators, the Gram matrix and all exclusions refer to the same
character kernels and the same solution of the four phase equations. -/
def DirectPair (m n : ℕ) (pm : m.Prime) (pn : n.Prime) : Prop :=
  letI : Fact (Nat.Prime m) := ⟨pm⟩
  letI : Fact (Nat.Prime n) := ⟨pn⟩
  ∃ (co : m.Coprime n) (p : Point) (K : Kernel (ZMod m)) (L : Kernel (ZMod n)),
    let e := (ZMod.chineseRemainder co).toAddEquiv
    let u := Direct.u K L p ∘ e
    let v := Direct.v K L p ∘ e
    let B := pullGram e (twoSheet (tile K L (gridA p)))
    let F := synthesis u v
    UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) ∧
    K.p=chi (F:=ZMod m) I ∧ L.p=chi (F:=ZMod n) I ∧
    ETF (synth u v) ∧ ExactGram u v B ∧ Conference B ∧ NoTemplate B ∧ ¬HasProduct B ∧
    Fintype.card (ZMod (m*n))=m*n ∧ Fintype.card (Site (ZMod (m*n)))=2*(m*n) ∧
    F*Fᴴ=(2:ℂ) • (1:Matrix (ZMod (m*n)) (ZMod (m*n)) ℂ) ∧
    Fᴴ*F=1+(Real.sqrt (2*((m*n:ℕ):ℝ)-1):ℂ)⁻¹ • B ∧
    B*B=((2:ℂ)*((m*n:ℕ):ℂ)-1) • (1:Matrix (Site (ZMod (m*n))) (Site (ZMod (m*n))) ℂ) ∧
    ∀ i j, i≠j → ‖ip (synth u v i) (synth u v j)‖=1/Real.sqrt (2*((m*n:ℕ):ℝ)-1)

theorem direct_of_phases {m n : ℕ} (pm : m.Prime) (pn : n.Prime)
    (hn : m<n) (am : m%4=3) (an : n%4=3)
    {p : Point} (hu : UnitPairs p) (he : balances m n p=0) (hs : Separated (palette p)) :
    DirectPair m n pm pn := by
  letI : Fact (Nat.Prime m) := ⟨pm⟩
  letI : Fact (Nat.Prime n) := ⟨pn⟩
  let co := (Nat.coprime_primes pm pn).mpr hn.ne
  let e := (ZMod.chineseRemainder co).toAddEquiv
  obtain ⟨K,eqk,hk⟩ := named_field (F:=ZMod m) (by rwa [ZMod.card])
  obtain ⟨L,eql,hl⟩ := named_field (F:=ZMod n) (by rwa [ZMod.card])
  have hb : balances (Fintype.card (ZMod m)) (Fintype.card (ZMod n)) p=0 := by
    rwa [ZMod.card,ZMod.card]
  have hh := (Direct.direct_frame hk hl hu).mpr hb
  have ho : ¬2∣Fintype.card (ZMod m × ZMod n) := by
    rw [Fintype.card_prod,ZMod.card,ZMod.card,Nat.prime_two.dvd_mul]
    omega
  have hp := every_palette hk hl hs ho
  have ha : Painted (tile K L (gridA p)) (palette p) := by
    intro u hu'
    obtain ⟨i,hi,_⟩ := colors hk hl p u hu'
    exact ⟨i,hi⟩
  have ht := full_obstruction (ha.clear (tile_star K L _) hs)
    (conference_of_gram hh.1 hh.2) hp
  obtain ⟨hf,hg,hp'⟩ := transport e hh.1 hh.2 hp
  have hc := conference_of_gram hf hg
  have hn' : Fintype.card (Site (ZMod (m*n)))=2*(m*n) := by
    simp [Site,ZMod.card,mul_comm]
  have hscale : FHTransfer.scale (ZMod (m*n))=Real.sqrt (2*((m*n:ℕ):ℝ)-1) := by
    rw [FHTransfer.scale,ZMod.card]
  refine ⟨co,p,K,L,hu,he,hs,eqk,eql,hf,hg,hc,ht.relabel (sites e),hp'.excludes_product,
    ZMod.card _,hn',operator hf,?_,?_,?_⟩
  · rw [←hscale]; exact exact_matrix hg
  · have h := hc.square
    rw [hn',Nat.cast_mul,Nat.cast_ofNat] at h
    exact h
  intro i j hij
  rw [hf.equal i j hij,hscale]

/-- A single threshold on the larger prime suffices, even with the smaller
prime fixed, even near the two exceptional directions. -/
theorem direct_family :
    ∃ N : ℕ, ∀ m n : ℕ, ∀ (pm : m.Prime) (pn : n.Prime),
      3≤m → m<n → N<n → m%4=3 → n%4=3 → DirectPair m n pm pn := by
  obtain ⟨N,h⟩ := uniform_balances
  refine ⟨N,?_⟩
  intro m n pm pn hm hn ht am an
  obtain ⟨p,hu,he,hs⟩ := h m n (by omega) hn.le ht
  exact direct_of_phases pm pn hn am an hu he hs

/-- The original finite certificate is an independent member of the same class. -/
theorem member_497 : DirectPair 7 71 (by decide) (by decide) := by
  obtain ⟨θ,⟨ht,he⟩,_⟩ := unique_in_box
  exact direct_of_phases _ _ (by decide) (by decide) (by decide)
    (valid_pairs he) (by simpa only [Nat.cast_ofNat] using concrete_balances he) (separated ht he)

end FHTransfer.Family
#print axioms FHTransfer.Family.direct_of_phases
#print axioms FHTransfer.Family.direct_family
#print axioms FHTransfer.Family.member_497
