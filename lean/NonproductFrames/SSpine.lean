import STwin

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

structure Thin (A : G → ℂ) (b : P × Q ≃+ G) : Prop where
  positive : ∀ a : P, a≠0 → ∀ u : G, u≠0 → A (b (a,0))*A (b (a,0))=A u*A u →
    ∃ z : P, z≠0 ∧ z≠-a ∧ u=b (z,0)
  negative : ∀ a : P, a≠0 → ∀ u : G, u≠0 → A (b (a,0))*A (b (a,0))≠-(A u*A u)

lemma left_ratio (A : G → ℂ) {x y : G} (h : x≠y) :
    ratio (sheet A) (x,false) (x,true) (y,false)=A (x-y)*A (x-y) := by
  simp [ratio,sheet,h]

lemma right_ratio (A : G → ℂ) {x y : G} (h : x≠y) :
    ratio (sheet A) (x,false) (x,true) (y,true)=
      -(conj (A (x-y))*conj (A (x-y))) := by
  simp [ratio,sheet,h]

omit [DecidableEq G] in
lemma vec_ne {a : P} (ha : a≠0) : b (a,0)≠0 := by simp [ha]

lemma Thin.axis (t : Thin A b) (h : Clear A) (x : G) {a : P} (ha : a≠0)
    {w : Site G} (hw : x≠w.1)
    (e : ratio (sheet A) (x,false) (x,true) (x-b (a,0),false)=
      ratio (sheet A) (x,false) (x,true) w) :
    ∃ z : P, z≠0 ∧ z≠-a ∧ w=(x-b (z,0),false) := by
  have hh : x≠x-b (a,0) := by
    intro he
    apply vec_ne (b:=b) ha
    exact (sub_sub_cancel x (b (a,0))).symm.trans (by rw [←he,sub_self])
  rw [left_ratio A hh,sub_sub_cancel] at e
  rcases w with ⟨y,_|_⟩
  · rw [left_ratio A hw] at e
    obtain ⟨z,hz,hm,he⟩ := t.positive a ha (x-y) (sub_ne_zero.mpr hw) e
    exact ⟨z,hz,hm,by rw [←he,sub_sub_cancel]⟩
  rw [right_ratio A hw,refl_entry h.herm] at e
  exact (t.negative a ha _ (neg_ne_zero.mpr (sub_ne_zero.mpr hw)) e).elim

lemma Block.shift [Fintype P] (h : Block (sheet A) e) (ha : Clear A) (hr : 4≤Fintype.card R)
    (t : Thin A b) (hp : Fintype.card P ≤ Fintype.card R) (x : G) (a : P) :
    (e (x,false)).1=(e (x-b (a,0),false)).1 := by
  classical
  by_cases hz : a=0
  · subst a; rw [show ((0:P),(0:Q))=0 from rfl,map_zero,sub_zero]
  by_contra he
  have htt : ∀ x : G, (e (x,false)).1=(e (x,true)).1 := fun x => h.twins ha hr (x,false)
  obtain ⟨U,hc,hu⟩ := h.copies (htt x) he
  let D := (Finset.univ.erase (0:P)).erase (-a)
  let f (z : P) : Site G := (x-b (z,0),false)
  have hs : U⊆D.image f := by
    intro w hw
    obtain ⟨h1,h2⟩ := hu w hw
    have h3 : x≠w.1 := by
      rcases w with ⟨y,_|_⟩
      · exact fun h => h1 (congrArg (fun y => (e (y,false)).1) h)
      exact fun h => h1 ((congrArg (fun y => (e (y,false)).1) h).trans (htt _))
    obtain ⟨z,hz,hn,he⟩ := t.axis ha x hz h3 h2
    exact Finset.mem_image.mpr ⟨z,by simp [D,hz,hn],he.symm⟩
  have hk := (Finset.card_le_card hs).trans Finset.card_image_le
  have ht : D.card+1+1=Fintype.card P := by
    have hh : -a∈Finset.univ.erase (0:P) := by simp [hz]
    rw [show D=(Finset.univ.erase (0:P)).erase (-a) from rfl,Finset.card_erase_add_one hh,
      Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]
  omega

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Thin.axis
#print axioms FHTransfer.Obstruction.Block.shift
#print axioms FHTransfer.Obstruction.left_ratio
#print axioms FHTransfer.Obstruction.right_ratio
#print axioms FHTransfer.Obstruction.vec_ne
