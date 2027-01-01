import Frames

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Transport of the generating pair along an additive isomorphism. -/
lemma rename (e : F ≃+ G) (h : Generated G) : Generated F := by
  obtain ⟨u,v,hv⟩ := h
  let d := Equiv.sumCongr e.toEquiv e.toEquiv
  let w := synth (u ∘ e) (v ∘ e)
  have hw (s : F ⊕ F) (i : F) : w s i=synth u v (d s) (e i) := by
    cases s <;> simp [w,synth,d,map_sub]
  have hip (s t : F ⊕ F) : ip (w s) (w t)=ip (synth u v (d s)) (synth u v (d t)) := by
    apply Fintype.sum_equiv e.toEquiv
    intro i
    rw [hw,hw]
    rfl
  refine ⟨u ∘ e,v ∘ e,?_,?_,?_⟩
  · intro s
    exact (hip s s).trans (hv.unit (d s))
  · intro i j
    have he := hv.tight (e i) (e j)
    simp only [e.injective.eq_iff] at he
    refine Eq.trans ?_ he
    apply Fintype.sum_equiv d
    intro s
    exact congrArg₂ (·*·) (hw s i) (congrArg (starRingEnd ℂ) (hw s j))
  · intro s t ht
    have he := hv.equal (d s) (d t) (fun x => ht (d.injective x))
    have hs : scale G=scale F := by
      rw [scale,scale,Fintype.card_congr e.toEquiv]
    rw [hs] at he
    exact (congrArg norm (hip s t)).trans he

lemma cyclic {m n : ℕ} [Fact (Nat.Prime m)] [Fact (Nat.Prime n)] (h : m≠n)
    (hh : Generated (ZMod m × ZMod n)) : Generated (ZMod (m*n)) := by
  have hc : m.Coprime n := (Nat.coprime_primes Fact.out Fact.out).mpr h
  exact rename (ZMod.chineseRemainder hc).toAddEquiv hh

end FHTransfer
#print axioms FHTransfer.rename
#print axioms FHTransfer.cyclic
