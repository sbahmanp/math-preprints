import SColor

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

lemma signs (hk : alternating K.p) (x : F) (hx : x≠0) :
    K.p x=I ∨ K.p x= -I := by
  have he := Complex.mul_conj' (K.p x)
  rw [odd_value K hk,K.unit x hx] at he
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [Complex.I_sq,sq]
  simpa using congrArg Neg.neg he

lemma colors (hk : alternating K.p) (hl : alternating L.p) (p : Point) (u : F × G) (hu : u≠0) :
    ∃ i : Fin 8, tile K L (gridA p) u=palette p i ∧
      (i.val<2 ↔ u.2=0) ∧ (2≤ i.val ∧ i.val<4 ↔ u.1=0) := by
  rcases u with ⟨x,y⟩
  by_cases hx : x=0
  · subst x
    have hy : y≠0 := fun h => hu (by rw [h]; rfl)
    rw [second_value K L _ hy]
    rcases signs hl y hy with e|e
    · exact ⟨2,by simp [gridA,e,palette,mul_comm],by simp [hy]⟩
    exact ⟨3,by simp [gridA,e,palette,mul_comm],by simp [hy]⟩
  by_cases hy : y=0
  · subst y
    rw [first_value K L _ hx]
    rcases signs hk x hx with e|e
    · exact ⟨0,by simp [gridA,e,palette,mul_comm],by simp [hx]⟩
    exact ⟨1,by simp [gridA,e,palette,mul_comm],by simp [hx]⟩
  rw [outer_value K L _ hx hy]
  rcases signs hk x hx with e|e <;> rcases signs hl y hy with f|f
  · exact ⟨4,by simp [gridA,e,f,palette]; ring,by simp [hx,hy]⟩
  · exact ⟨5,by simp [gridA,e,f,palette]; ring,by simp [hx,hy]⟩
  · exact ⟨6,by simp [gridA,e,f,palette]; ring,by simp [hx,hy]⟩
  exact ⟨7,by simp [gridA,e,f,palette]; ring,by simp [hx,hy]⟩

theorem prime_palette (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (h : Separated (palette p))
    (hp : Nat.Prime (Fintype.card F)) (hq : Nat.Prime (Fintype.card G))
    (hs : 4≤Fintype.card F) (ht : 4≤Fintype.card G) (hd : Fintype.card F≠Fintype.card G) :
    Primitive (sheet (tile K L (gridA p))) := by
  have c := colors hk hl p
  have a : Painted (tile K L (gridA p)) (palette p) := by
    intro u hu
    obtain ⟨i,hi,_⟩ := c u hu
    exact ⟨i,hi⟩
  have b : Stripe (tile K L (gridA p)) (palette p) (AddEquiv.refl (F × G)) := by
    refine ⟨fun i => i.val<2,by intro i hi; omega,?_⟩
    intro u hu
    obtain ⟨i,hi,hj,_⟩ := c u hu
    exact ⟨i,hi,hj⟩
  have d : Stripe (tile K L (gridA p)) (palette p) (AddEquiv.prodComm : G × F ≃+ F × G) := by
    refine ⟨fun i => 2≤ i.val ∧ i.val<4,fun _ hi => hi.2,?_⟩
    intro u hu
    obtain ⟨i,hi,_,hj⟩ := c u hu
    exact ⟨i,hi,hj⟩
  have hh := tile_star K L (gridA p)
  exact primitive (a.clear hh h) (b.thin hh h) (d.thin hh h) hp hq hs ht hd

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.signs
#print axioms FHTransfer.Obstruction.colors
#print axioms FHTransfer.Obstruction.prime_palette
