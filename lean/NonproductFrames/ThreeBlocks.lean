import Closed

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : G → ℂ} {e : Site G ≃ R × C}

lemma Clear.opposite (h : Clear A) {x y : Site G} (hxy : x.1≠y.1) :
    ratio (sheet A) x y (twin x)= -ratio (sheet A) x y (twin y) := by
  have he : A (y.1-x.1)=conj (A (x.1-y.1)) := by
    rw [refl_entry h.herm,neg_sub]
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;>
    simp only at hxy he <;> simp [ratio,sheet,twin,hxy,hxy.symm,he] <;> ring

lemma Clear.different (h : Clear A) {x y : Site G} (hxy : x.1≠y.1) :
    ratio (sheet A) x y (twin x)≠ratio (sheet A) x y (twin y) := by
  intro he
  have hn : ‖ratio (sheet A) x y (twin x)‖=1 := by
    have hy : Signed A (sheet A y (twin x)) := h.signed hxy.symm
    rw [ratio,norm_mul,norm_conj,hy.norm h,mul_one]
    rcases x with ⟨x,_|_⟩ <;> simp [sheet,twin]
  have hz : ratio (sheet A) x y (twin x)=0 := by
    linear_combination (h.opposite hxy+he)/2
  simp [hz] at hn

lemma Block.pair_all (h : Block (sheet A) e) (ha : Clear A) (hr : 3≤Fintype.card R)
    (x : Site G) : (e x).1=(e (twin x)).1 := by
  classical
  obtain ⟨y,hxy,hy⟩ := h.peer x
  have split (a b : Site G) (h1 : a≠b) (h2 : a.1=b.1) : b=twin a := by
    rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp_all [twin]
  by_contra hz
  have hne : x.1≠y.1 := fun he => hz (by rwa [←split x y hy he])
  obtain ⟨U,hc,hu⟩ := h.copies hxy hz
  have hsub : U⊆{twin x} := by
    intro w hw
    obtain ⟨ho,he⟩ := hu w hw
    rcases ha.only hne he with h1|h2
    · simp [split x w (fun hw => ho (hw ▸ rfl)) h1]
    have hyw : y≠w := by rintro rfl; exact ho hxy
    rw [split y w hyw h2] at he
    exact False.elim (ha.different hne he)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  omega

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Clear.opposite
#print axioms FHTransfer.Obstruction.Clear.different
#print axioms FHTransfer.Obstruction.Block.pair_all
