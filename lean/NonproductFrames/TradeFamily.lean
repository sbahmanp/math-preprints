import TradeStationary

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

open FHTransfer.Family

variable {T : Type} [Fintype T] [DecidableEq T]

/-- The nearest different labeled Hermitian conference matrix is unique,
is obtained by changing matching signs, and belongs to a different
projective class from the starting matrix. -/
structure UniqueNeighbor (X : Matrix (Site T) (Site T) ℂ) : Prop where
  valid : Conference X
  other_valid : Conference (flipVertical X)
  changes : distance X (flipVertical X)=Fintype.card (Site T)
  dual : Moves (-X) (flipVertical X) (mate T)
  distinct : ¬Congruent X (flipVertical X)
  only : ∀ Y : Matrix (Site T) (Site T) ℂ, Conference Y →
    distance X Y≤Fintype.card (Site T) → Y=X ∨ Y=flipVertical X

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {A : H → ℂ}

lemma no_duality (ha : Clear A) (h0 : A 0=0) (hh : 4≤Fintype.card H) :
    ¬Congruent (twoSheet A) (-(twoSheet A)) := by
  intro hc
  obtain ⟨e,he⟩ := hc.trans (mirror_minus ha.herm)
  have he' : Moves (sheet A) (mirror (sheet A)) e := he
  have ht := tracks_sign (by omega) hh ha ha h0 h0 he'.mirrored
  contradiction

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point} {e : Equiv.Perm (Site (F × G))}

theorem unique_neighbor (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) (hm : Fintype.card F=3 ∨ 6≤Fintype.card F)
    (hn : 6≤Fintype.card G) (hx : Conference (twoSheet (tile K L (gridA p)))) :
    UniqueNeighbor (twoSheet (tile K L (gridA p))) := by
  let A := tile K L (gridA p)
  let X := twoSheet A
  have hh : 4≤Fintype.card (F × G) := by
    rw [Fintype.card_prod]
    exact (show 4≤3*6 by decide).trans (Nat.mul_le_mul (by omega) hn)
  have ht : 3≤Fintype.card (Site (F × G)) := by
    rw [Fintype.card_prod,Fintype.card_bool]
    omega
  have ha : Clear A := palette_clear hk hl hs
  have h0 : A 0=0 := hollow _ _ _
  have hp := phase_diff ha h0
  have hc : Coherent (sheet A) := by
    rw [exact_companion h0];exact paired_coherent hp hp.mirrored
  obtain ⟨hy,hd,hf,hu⟩ := natural_alternative hx hc ht
  refine ⟨hx,hy,hd,hf,?_,?_⟩
  · intro h
    exact no_duality ha h0 hh (h.trans (Congruent.symm ⟨mate _,hf⟩))
  intro Y hY he
  by_cases h : X=Y
  · exact Or.inl h.symm
  obtain ⟨m,hm'⟩ := minimum_matching hx hY h he
  have hr : Rival (sheet (tile K L (gridA p))) m := hm'.rival hx hY
  rw [hr.unique hk hl hs hm hn] at hm'
  exact Or.inr (hu Y hY hm')

/-- One uniform cutoff for the direct synthesis, absence of templates,
and exact minimum-entry rigidity, simultaneously for all kernel inputs. -/
theorem uniform_nearest :
    ∃ N : ℕ, ∀ m n : ℕ, m%4=3 → n%4=3 → m≤n → N<n → ∃ p : Point,
    UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) ∧
    ∀ (U V : Type) [AddCommGroup U] [Fintype U] [DecidableEq U]
      [AddCommGroup V] [Fintype V] [DecidableEq V]
      (K : Kernel U) (L : Kernel V), Fintype.card U=m → Fintype.card V=n →
      alternating K.p → alternating L.p →
      Built K L p ∧ UniqueNeighbor (twoSheet (tile K L (gridA p))) := by
  obtain ⟨N,h⟩ := composition
  refine ⟨max N 5,?_⟩
  intro m n hm hn he hN
  obtain ⟨p,hu,hb,hs,hp⟩ := h m n hm hn he (by omega)
  refine ⟨p,hu,hb,hs,?_⟩
  intro U V _ _ _ _ _ _ K L hf hg hk hl
  have hd := hp U V K L hf hg hk hl
  exact ⟨hd,unique_neighbor hk hl hs (by omega) (by omega) hd.2.2.1⟩

end FHTransfer.Trades
#print axioms FHTransfer.Trades.no_duality
#print axioms FHTransfer.Trades.unique_neighbor
#print axioms FHTransfer.Trades.uniform_nearest
