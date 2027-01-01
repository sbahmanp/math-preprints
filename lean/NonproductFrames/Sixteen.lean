import Faces
import Complement
import Faithful

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 800000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
variable {m n : ℕ} {p : Ind → Point}

def Realizes {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (u v : G → ℂ) (B : Site G → Site G → ℂ) :=
  ETF (synth u v) ∧ ExactGram u v B ∧ Conference (Matrix.of B) ∧ NoTemplate B ∧ ¬HasProduct B

def genLeft (K : Kernel F) (L : Kernel G) (p : Ind → Point) (i : Faces) :=
  if i.2 then reflected (Direct.v K L (p i.1)) else Direct.u K L (p i.1)

def genRight (K : Kernel F) (L : Kernel G) (p : Ind → Point) (i : Faces) :=
  if i.2 then -reflected (Direct.u K L (p i.1)) else Direct.v K L (p i.1)

lemma no_product {G : Type} {B : Site G → Site G → ℂ} (ht : NoTemplate B) : ¬HasProduct B := by
  rintro ⟨R,C,i,j,_,e,s,h,Y,a,hr,hc,_,_,hs,ha,hb⟩
  exact ht R C e hr hc ⟨s,h,a,hs,ha,hb⟩

theorem Classification.realizes (hc : Classification m n p)
    (hm : m%4=3) (hn : n%4=3)
    (hf : Fintype.card F=m) (hg : Fintype.card G=n)
    (hk : alternating K.p) (hl : alternating L.p) (i : Faces) :
    Realizes (genLeft K L p i) (genRight K L p i) (face K L p i) := by
  obtain ⟨a,b,c,d,e,_⟩ := hc.built hm hn hf hg hk hl i.1
  rcases i with ⟨i,_|_⟩
  · exact ⟨a,b,c,d,e⟩
  have ht : NoTemplate (-sig K L (p i)) := no_template_neg d
  have hg' := complement_etf a
  have he := complement_gram b
  exact ⟨hg',he,conference_of_gram hg' he,ht,no_product ht⟩

/-- Exact switching classes for the four-phase ansatz and its complements.
The cutoff here may depend on the fixed left order. -/
theorem sixteen (m : ℕ) (hm : 11≤m) (am : m%4=3) :
    ∃ N : ℕ, ∀ n : ℕ, N<n → n%4=3 → ∃ p : Ind → Point, Classification m n p ∧
    ∀ (F G : Type) [AddCommGroup F] [Fintype F] [DecidableEq F]
      [AddCommGroup G] [Fintype G] [DecidableEq G]
      (K : Kernel F) (L : Kernel G), Fintype.card F=m → Fintype.card G=n →
      alternating K.p → alternating L.p →
      (∀ i, Realizes (genLeft K L p i) (genRight K L p i) (face K L p i)) ∧
      (∀ i j, Congruent (face K L p i) (face K L p j) → i=j) ∧
      (∀ x, Solution m n x → ∃! i, Congruent (sig K L x) (sig K L (p i))) := by
  obtain ⟨N,hN⟩ := classify hm
  refine ⟨max N m,?_⟩
  intro n hn an
  obtain ⟨p,hp⟩ := hN n (by omega)
  refine ⟨p,hp,?_⟩
  intro F G _ _ _ _ _ _ K L hf hg hk hl
  haveI : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have a : 4≤Fintype.card F := by omega
  have b : 4≤Fintype.card G := by omega
  exact ⟨hp.realizes am an hf hg hk hl,
    fun i j h => ((hp.faces a b hk hl hk hl i j).mp h).1,fun _ h => hp.represents a b hk hl h⟩

end FHTransfer.Branches
#print axioms FHTransfer.Branches.no_product
#print axioms FHTransfer.Branches.Classification.realizes
#print axioms FHTransfer.Branches.sixteen
