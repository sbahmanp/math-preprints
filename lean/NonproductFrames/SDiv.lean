import SSpine

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : G → ℂ} {e : Site G ≃ R × C}
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] {b : P × Q ≃+ G}

lemma Block.outer_independent [Fintype P] (h : Block (sheet A) e) (ha : Clear A)
    (hr : 4≤Fintype.card R) (t : Thin A b) (hp : Fintype.card P≤Fintype.card R)
    (x : P) (y : Q) (i : Bool) :
    (e (b (x,y),i)).1=(e (b (0,y),false)).1 := by
  have hu := h.shift ha hr t hp (b (x,y)) x
  rw [←map_sub,show (x,y)-(x,(0:Q))=((0:P),y) by ext <;> simp] at hu
  cases i
  · exact hu
  exact (h.twins ha hr (b (x,y),false)).symm.trans hu

theorem Block.divisor [Fintype P] [Fintype Q] (h : Block (sheet A) e)
    (ha : Clear A) (hr : 4≤Fintype.card R) (t : Thin A b)
    (hp : Fintype.card P≤Fintype.card R) :
    2*Fintype.card P ∣ Fintype.card C := by
  classical
  let f := (Equiv.prodCongr b.toEquiv (Equiv.refl Bool)).trans e
  let r := (e (0,false)).1
  let sc (p : R × C) := if p.1=r then 1 else 0
  let v (y : Q) := sc (e (b (0,y),false))
  have hs : (∑ u,sc (f u))=Fintype.card C := by
    rw [Equiv.sum_comp f sc,Fintype.sum_prod_type]
    have hg (x : R) : (∑ y : C,sc (x,y))=if x=r then Fintype.card C else 0 := by
      by_cases h : x=r <;> simp [sc,h]
    simp only [hg]
    simp
  have ht (x : P) (y : Q) (i : Bool) : sc (f ((x,y),i))=v y := by
    change (if (e (b (x,y),i)).1=r then 1 else 0)=v y
    rw [h.outer_independent ha hr t hp x y i]
  refine ⟨∑ y,v y,?_⟩
  rw [←hs]
  simp only [Fintype.sum_prod_type,ht,Finset.sum_const,Finset.card_univ,
    Fintype.card_bool,smul_eq_mul,←Finset.mul_sum]
  ring

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Block.outer_independent
#print axioms FHTransfer.Obstruction.Block.divisor
