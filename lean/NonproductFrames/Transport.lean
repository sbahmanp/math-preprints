import NoProduct
import Conference
import Reindex

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]

def sites (e : F ≃+ G) : Site F ≃ Site G := Equiv.prodCongr e.toEquiv (Equiv.refl Bool)

def pullGram (e : F ≃+ G) (B : Matrix (Site G) (Site G) ℂ) : Matrix (Site F) (Site F) ℂ :=
  Matrix.of (fun i j => B (sites e i) (sites e j))

theorem transport (e : F ≃+ G) {u v : G → ℂ} {B : Matrix (Site G) (Site G) ℂ}
    (hv : ETF (synth u v)) (he : ExactGram u v B) (hp : Primitive B) :
    ETF (synth (u ∘ e) (v ∘ e)) ∧ ExactGram (u ∘ e) (v ∘ e) (pullGram e B) ∧
    Primitive (pullGram e B) := by
  let d := Equiv.sumCongr e.toEquiv e.toEquiv
  let w := synth (u ∘ e) (v ∘ e)
  have hw (s : F ⊕ F) (i : F) : w s i=synth u v (d s) (e i) := by
    cases s <;> simp [w,synth,d,map_sub]
  have hip (s t : F ⊕ F) : ip (w s) (w t)=ip (synth u v (d s)) (synth u v (d t)) := by
    apply Fintype.sum_equiv e.toEquiv
    intro i
    rw [hw,hw]
    rfl
  have hw' (s : Site F) : d (wrap s)=wrap (sites e s) := by
    rcases s with ⟨_,_|_⟩ <;> rfl
  refine ⟨?_,?_,hp.relabel (sites e)⟩
  · refine ⟨?_,?_,?_⟩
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
  intro s t
  have hs : scale G=scale F := by rw [scale,scale,Fintype.card_congr e.toEquiv]
  have hh := hip (wrap s) (wrap t)
  rw [hw',hw',he,hs] at hh
  simp only [(sites e).injective.eq_iff] at hh
  exact hh

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.transport
