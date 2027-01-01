import SBlock

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : G → ℂ} {e : Site G ≃ R × C}

structure Clear (A : G → ℂ) : Prop where
  herm : reflected A=A
  unit : ∀ i, i≠0 → ‖A i‖=1
  safe : ∀ i j k, i≠0 → j≠0 → k≠0 → (A i*A j*A k).re≠0

def twin (x : Site G) : Site G := (x.1,!x.2)
def Signed (A : G → ℂ) (z : ℂ) := ∃ i, i≠0 ∧ (z=A i ∨ z= -A i)

omit [DecidableEq G] in
lemma Signed.norm {z : ℂ} (h : Signed A z) (ha : Clear A) : ‖z‖=1 := by
  obtain ⟨i,hi,rfl|rfl⟩ := h <;> simp [ha.unit i hi]

omit [DecidableEq G] in
lemma Signed.bar {z : ℂ} (h : Signed A z) (ha : Clear A) : Signed A (conj z) := by
  obtain ⟨i,hi,rfl|rfl⟩ := h
  · exact ⟨-i,neg_ne_zero.mpr hi,Or.inl (refl_entry ha.herm _)⟩
  exact ⟨-i,neg_ne_zero.mpr hi,Or.inr (by rw [map_neg,refl_entry ha.herm])⟩

lemma Clear.signed (h : Clear A) {x y : Site G} (he : x.1≠y.1) :
    Signed A (sheet A x y) := by
  unfold sheet
  have hu : Signed A (A (x.1-y.1)) := ⟨_,sub_ne_zero.mpr he,Or.inl rfl⟩
  rw [if_neg he]
  split
  · split
    · exact ⟨_,sub_ne_zero.mpr he,Or.inr rfl⟩
    exact hu
  exact hu.bar h

omit [DecidableEq G] in
lemma Clear.nonzero (h : Clear A) {x y z : ℂ} (hx : Signed A x) (hy : Signed A y)
    (hz : Signed A z) : (x*y*z).re≠0 := by
  obtain ⟨i,hi,h1⟩ := hx
  obtain ⟨j,hj,h2⟩ := hy
  obtain ⟨k,hk,h3⟩ := hz
  have hs := h.safe i j k hi hj hk
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> rcases h3 with rfl|rfl <;>
    simp only [mul_neg,neg_mul,neg_neg,neg_re,ne_eq,neg_eq_zero] <;> exact hs

lemma twin_re (x : Site G) : (sheet A x (twin x)).re=0 := by
  rcases x with ⟨x,_|_⟩ <;> simp [sheet,twin]

lemma Clear.only (h : Clear A) {x y w : Site G} (hxy : x.1≠y.1)
    (hw : ratio (sheet A) x y (twin x)=ratio (sheet A) x y w) :
    x.1=w.1 ∨ y.1=w.1 := by
  by_contra! e
  have hs : Signed A (sheet A y (twin x)) := h.signed hxy.symm
  have hn := h.nonzero (h.signed e.1) ((h.signed e.2).bar h) hs
  have h1 : conj (sheet A y (twin x))*sheet A y (twin x)=1 := by
    rw [mul_comm,Complex.mul_conj',hs.norm h]
    norm_num
  apply hn
  rw [←show _=sheet A x w*conj (sheet A y w) from hw,ratio,mul_assoc,h1,mul_one,twin_re]

lemma Block.twins (h : Block (sheet A) e) (ha : Clear A) (hr : 4≤Fintype.card R)
    (x : Site G) : (e x).1=(e (twin x)).1 := by
  classical
  obtain ⟨y,hxy,hy⟩ := h.peer x
  have split (a b : Site G) (h1 : a≠b) (h2 : a.1=b.1) : b=twin a := by
    rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp_all [twin]
  by_contra hz
  have hne : x.1≠y.1 := fun he => hz (by rwa [←split x y hy he])
  obtain ⟨U,hc,hu⟩ := h.copies hxy hz
  have hsub : U⊆{twin x,twin y} := by
    intro w hw
    obtain ⟨ho,he⟩ := hu w hw
    rcases ha.only hne he with h1|h2
    · simp [split x w (fun hw => ho (hw ▸ rfl)) h1]
    have hyw : y≠w := by rintro rfl; exact ho hxy
    simp [split y w hyw h2]
  have hle := (Finset.card_le_card hsub).trans
    (Finset.card_insert_le (twin x) {twin y})
  rw [Finset.card_singleton] at hle
  omega

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Clear.only
#print axioms FHTransfer.Obstruction.Block.twins
#print axioms FHTransfer.Obstruction.Signed.norm
#print axioms FHTransfer.Obstruction.Signed.bar
#print axioms FHTransfer.Obstruction.Clear.signed
#print axioms FHTransfer.Obstruction.Clear.nonzero
#print axioms FHTransfer.Obstruction.twin_re
