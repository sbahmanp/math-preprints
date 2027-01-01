import ThreeBlocks

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : G → ℂ} {e : Site G ≃ R × C}
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] {b : P × Q ≃+ G}

/-- The sign makes the twin-row ratio Hermitian away from the twins. -/
def oriented (A : G → ℂ) (x y : Site G) : ℂ :=
  orientation x * ratio (sheet A) x (twin x) y

lemma Clear.oriented_swap (ha : Clear A) {x y : Site G} (hxy : x.1≠y.1) :
    oriented A x y=conj (oriented A y x) := by
  have he : A (y.1-x.1)=conj (A (x.1-y.1)) := by
    rw [refl_entry ha.herm,neg_sub]
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;>
    simp only at hxy he <;> simp [oriented,orientation,twin,ratio,sheet,hxy,hxy.symm,he]

lemma Block.distinct (h : Block (sheet A) e) (ha : Clear A) (hr : 3≤Fintype.card R)
    {x y : Site G} (hxy : (e x).1≠(e y).1) : x.1≠y.1 := by
  intro hv
  apply hxy
  have : x=y ∨ twin x=y := by
    rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;> simp_all [twin]
  rcases this with h'|h'
  · rw [h']
  rw [←h']
  exact h.pair_all ha hr x

lemma Block.repeat_oriented (h : Block (sheet A) e) (ha : Clear A) (hr : 3≤Fintype.card R)
    {x y z : Site G} (hxy : (e x).1≠(e y).1) (hxz : (e x).1≠(e z).1)
    (hyz : (e y).2=(e z).2) : oriented A x y=oriented A x z := by
  unfold oriented
  rw [h.repeat_ratio (h.pair_all ha hr x) hxy hxz hyz]

/-- Every transversal of three blocks at a fixed inner index has real
oriented twin-row ratios. No cardinal divisibility assumption occurs. -/
theorem Block.real_triangle (h : Block (sheet A) e) (ha : Clear A) (hr : 3≤Fintype.card R)
    {x y z : Site G} (hxy : (e x).1≠(e y).1) (hyz : (e y).1≠(e z).1) (hxz : (e x).1≠(e z).1)
    (ixy : (e x).2=(e y).2) (iyz : (e y).2=(e z).2) :
    oriented A x y=oriented A y x := by
  calc
    _ = oriented A x z := h.repeat_oriented ha hr hxy hxz iyz
    _ = conj (oriented A z x) := ha.oriented_swap (h.distinct ha hr hxz)
    _ = conj (oriented A z y) := by rw [h.repeat_oriented ha hr hxz.symm hyz.symm ixy]
    _ = oriented A y z := (ha.oriented_swap (h.distinct ha hr hyz)).symm
    _ = oriented A y x := h.repeat_oriented ha hr hyz hxy.symm (ixy.trans iyz).symm

omit [DecidableEq G] in
lemma Thin.asymmetric (t : Thin A b) {a : P} (ha : a≠0) :
    A (b (a,0))*A (b (a,0))≠A (-(b (a,0)))*A (-(b (a,0))) := by
  intro h
  obtain ⟨z,hz,hn,he⟩ := t.positive a ha _ (neg_ne_zero.mpr (vec_ne ha)) h
  apply hn
  rw [←map_neg] at he
  simpa using congrArg Prod.fst (b.injective he.symm)

lemma Block.same_coset (h : Block (sheet A) e) (ha : Clear A) (hr : 3≤Fintype.card R)
    (t : Thin A b) (x : G) (a : P) :
    (e (x,false)).1=(e (x-b (a,0),false)).1 := by
  classical
  by_cases hz : a=0
  · subst a; rw [show ((0:P),(0:Q))=0 from rfl,map_zero,sub_zero]
  by_contra he
  let u : Site G := (x,false)
  let y : Site G := (x-b (a,0),false)
  change (e u).1≠(e y).1 at he
  have hs : ∃ i : R, (e u).1≠i ∧ (e y).1≠i := by
    by_contra! hn
    have hsub : (Finset.univ : Finset R)⊆{(e u).1,(e y).1} := by
      intro i _
      simp
      by_cases hp : (e u).1=i
      · exact Or.inl hp.symm
      exact Or.inr (hn i hp).symm
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le (e u).1 {(e y).1})
    rw [Finset.card_univ,Finset.card_singleton] at hle
    omega
  obtain ⟨i,hi,hj⟩ := hs
  let z := e.symm (i,(e y).2)
  let w := e.symm ((e u).1,(e y).2)
  have huz : (e u).1≠(e z).1 := by simpa [z]
  have hyz : (e y).1≠(e z).1 := by simpa [z]
  have iyz : (e y).2=(e z).2 := by simp [z]
  have her := h.real_triangle ha hr hyz
    (show (e z).1≠(e w).1 by simpa [z,w] using hi.symm)
    (by simpa [w] using he.symm) iyz (by simp [z,w])
  have ht := h.repeat_ratio (h.pair_all ha hr u) he huz iyz
  obtain ⟨c,_,_,hc⟩ := t.axis ha x hz (h.distinct ha hr huz) ht
  have hne := h.distinct ha hr hyz
  rw [hc] at hne her
  change x-b (a,0)≠x-b (c,0) at hne
  have hca : c-a≠0 := sub_ne_zero.mpr (by intro h';rw [h'] at hne;exact hne rfl)
  have eq : (x-b (a,0))-(x-b (c,0))=b (c-a,0) := by
    rw [sub_sub_sub_cancel_left,←map_sub]; simp
  have ee : (x-b (c,0))-(x-b (a,0))= -b (c-a,0) := by rw [←eq,neg_sub]
  apply t.asymmetric hca
  simpa only [y,oriented,orientation,twin,Bool.not_false,Bool.false_eq_true,if_false,one_mul,left_ratio A hne,
    left_ratio A hne.symm,eq,ee] using her

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Clear.oriented_swap
#print axioms FHTransfer.Obstruction.Block.distinct
#print axioms FHTransfer.Obstruction.Block.repeat_oriented
#print axioms FHTransfer.Obstruction.Block.real_triangle
#print axioms FHTransfer.Obstruction.Thin.asymmetric
#print axioms FHTransfer.Obstruction.Block.same_coset
