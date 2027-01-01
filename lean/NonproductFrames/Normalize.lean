import Signs
import Classify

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
variable {m n : ℝ} {p : Point}

theorem normalize (hk : alternating K.p) (hl : alternating L.p) (he : Solution m n p) :
    ∃ q, Solution m n q ∧ Standard q ∧ Congruent (sig K L p) (sig K L q) := by
  obtain ⟨a,he1,hc1,h0⟩ :
      ∃ q, Solution m n q ∧ Congruent (sig K L p) (sig K L q) ∧ 0≤q 0 := by
    rcases le_total 0 (p 0) with hp|hp
    · exact ⟨p,he,(Congruent.refl _),hp⟩
    exact ⟨reverseOuter p,he.apply_reverseOuter,outer_flip K L p,neg_nonneg.mpr hp⟩
  obtain ⟨b,he2,hc2,h0,h3⟩ :
      ∃ q, Solution m n q ∧ Congruent (sig K L p) (sig K L q) ∧ 0≤q 0 ∧ 0≤q 3 := by
    rcases le_total 0 (a 3) with hp|hp
    · exact ⟨a,he1,hc1,h0,hp⟩
    exact ⟨invertRight a,he1.apply_invertRight,hc1.trans (right_flip K hl a),h0,neg_nonneg.mpr hp⟩
  obtain ⟨c,he3,hc3,h0,h3,h7⟩ :
      ∃ q, Solution m n q ∧ Congruent (sig K L p) (sig K L q) ∧ 0≤q 0 ∧ 0≤q 3 ∧ 0≤q 7 := by
    rcases le_total 0 (b 7) with hp|hp
    · exact ⟨b,he2,hc2,h0,h3,hp⟩
    exact ⟨reverseBoth b,he2.apply_reverseBoth,hc2.trans (both_flip K L b),h0,h3,neg_nonneg.mpr hp⟩
  obtain ⟨d,he4,hc4,h0,h3,h7,h5⟩ :
      ∃ q, Solution m n q ∧ Congruent (sig K L p) (sig K L q) ∧ 0≤q 0 ∧ 0≤q 3 ∧ 0≤q 7 ∧ 0≤q 5 := by
    rcases le_total 0 (c 5) with hp|hp
    · exact ⟨c,he3,hc3,h0,h3,h7,hp⟩
    exact ⟨invertLeft c,he3.apply_invertLeft,hc3.trans (left_flip hk L c),h0,h3,h7,neg_nonneg.mpr hp⟩
  exact ⟨d,he4,⟨h0,h3,h5,h7⟩,hc4⟩

end FHTransfer.Branches
#print axioms FHTransfer.Branches.normalize
