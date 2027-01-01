import Rigidity
import Classes
import Duality

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 550000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
variable {P Q : Type} [AddCommGroup P] [Fintype P] [DecidableEq P]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {U : Kernel P} {V : Kernel Q}

variable {m n : ℕ} {p : Ind → Point}

theorem Classification.no_mirror [Nontrivial P] (hc : Classification m n p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (i j : Ind) :
    ¬Congruent (sig K L (p i)) (mirror (sig U V (p j))) := by
  rintro ⟨e,he⟩
  have ht := he.mirrored
  obtain ⟨f,_,hf⟩ := ht.descend (all_recurrent hk hl hm hn) (palette_clear hu hv (hc.sep j))
  have h := projected_measure hk hl hu hv hm (hc.good i).1.1 (hc.good j).1.1
    (hc.good i).2.2.2 (hc.good j).2.2.2 f hf
  have heq := hc.apart h
  subst j
  exact (by decide : true≠false) (ht.rigid hm hn hk hl hu hv (hc.sep i)).1

theorem Classification.no_dual [Nontrivial P] (hc : Classification m n p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (i j : Ind) :
    ¬Congruent (sig K L (p i)) (-sig U V (p j)) := by
  intro he
  exact hc.no_mirror hm hn hk hl hu hv i j (he.trans (mirror_minus (tile_star U V _)))

abbrev Faces := Ind × Bool

lemma num_faces : Fintype.card Faces=16 := by simp [Faces,Ind]

def face (K : Kernel F) (L : Kernel G) (p : Ind → Point) (i : Faces) :=
  if i.2 then -sig K L (p i.1) else sig K L (p i.1)

theorem Classification.faces [Nontrivial P] (hc : Classification m n p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (i j : Faces) :
    Congruent (face K L p i) (face U V p j) ↔
      i=j ∧ (∃ g : F ≃ P, Carries K U g) ∧ (∃ k : G ≃ Q, Carries L V k) := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩
  · simpa [face] using hc.switch_iff hm hn hk hl hu hv i j
  · simp [face,hc.no_dual hm hn hk hl hu hv i j]
  · simp [face]
    intro he
    exact hc.no_dual hm hn hk hl hu hv i j (by simpa using he.minus)
  have he : Congruent (-sig K L (p i)) (-sig U V (p j)) ↔
      Congruent (sig K L (p i)) (sig U V (p j)) :=
    ⟨fun h => by simpa using h.minus,fun h => h.minus⟩
  simpa [face,he] using hc.switch_iff hm hn hk hl hu hv i j

end FHTransfer.Branches
#print axioms FHTransfer.Branches.Classification.no_mirror
#print axioms FHTransfer.Branches.Classification.no_dual
#print axioms FHTransfer.Branches.num_faces
#print axioms FHTransfer.Branches.Classification.faces
