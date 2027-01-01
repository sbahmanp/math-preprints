import Frames

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {R C : Type} [Fintype R] [Fintype C]
abbrev Site (G : Type) := G × Bool

def sheet (A : G → ℂ) (x y : Site G) : ℂ :=
  if x.2=y.2 then if x.2 then -A (x.1-y.1) else A (x.1-y.1)
  else if x.1=y.1 then if x.2 then -I else I else conj (A (x.1-y.1))

def ratio {T : Type} (B : T → T → ℂ) (x y z : T) := B x z * conj (B y z)

variable {T : Type}

/-- Only the off-block entries of a switched Kronecker product are needed. -/
structure Block (B : T → T → ℂ) (e : T ≃ R × C) : Prop where
  outer : 1 < Fintype.card R
  inner : 1 < Fintype.card C
  shape : 2 < Fintype.card R ∨ 2 ∣ Fintype.card C
  product : ∃ (s : R → R → ℂ) (h : C → C → ℂ) (a : T → ℂ),
    (∀ i j, i≠j → ‖s i j‖=1) ∧ (∀ x, ‖a x‖=1) ∧
    ∀ x z, (e x).1 ≠ (e z).1 → B x z=a x*s (e x).1 (e z).1*h (e x).2 (e z).2*conj (a z)

variable {B : T → T → ℂ} {e : T ≃ R × C}

lemma Block.repeat_ratio (h : Block B e) {x y z w : T}
    (hxy : (e x).1=(e y).1) (hxz : (e x).1≠(e z).1) (hxw : (e x).1≠(e w).1)
    (hzw : (e z).2=(e w).2) : ratio B x y z=ratio B x y w := by
  obtain ⟨s,u,a,hs,ha,he⟩ := h.product
  have aux (t : T) (ht : (e x).1≠(e t).1) :
      ratio B x y t=a x*conj (a y)*u (e x).2 (e t).2*conj (u (e y).2 (e t).2) := by
    have hyt : (e y).1≠(e t).1 := by rwa [← hxy]
    have h1 : s (e x).1 (e t).1*conj (s (e x).1 (e t).1)=1 := by
      rw [Complex.mul_conj',hs _ _ ht]; norm_num
    have h2 : a t*conj (a t)=1 := by rw [Complex.mul_conj',ha]; norm_num
    rw [ratio,he x t ht,he y t hyt,←hxy]
    simp only [map_mul,starRingEnd_self_apply]
    trans a x*conj (a y)*u (e x).2 (e t).2*conj (u (e y).2 (e t).2)*
        (s (e x).1 (e t).1*conj (s (e x).1 (e t).1))*(a t*conj (a t))
    · ring
    rw [h1,h2,mul_one,mul_one]
  rw [aux z hxz,aux w hxw,hzw]

lemma Block.copies (h : Block B e) {x y z : T} (hxy : (e x).1=(e y).1)
    (hxz : (e x).1≠(e z).1) :
    ∃ U : Finset T, U.card+1=Fintype.card R ∧
      ∀ w∈U, (e x).1≠(e w).1 ∧ ratio B x y z=ratio B x y w := by
  classical
  let f (i : R) := e.symm (i,(e z).2)
  have hi : Function.Injective f := fun _ _ hh => (Prod.mk.inj (e.symm.injective hh)).1
  refine ⟨(Finset.univ.erase (e x).1).image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi,
      Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  have hh : (e x).1≠(e (f i)).1 := by simpa [f] using (Finset.mem_erase.mp hi).1.symm
  exact ⟨hh,h.repeat_ratio hxy hxz hh (by simp [f])⟩

lemma Block.peer (h : Block B e) (x : T) :
    ∃ y, (e x).1=(e y).1 ∧ x≠y := by
  haveI : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp h.inner
  obtain ⟨c,hc⟩ := exists_ne (e x).2
  refine ⟨e.symm ((e x).1,c),by simp,?_⟩
  intro he
  apply hc
  exact (show c=(e (e.symm ((e x).1,c))).2 by simp).trans (congrArg (fun a => (e a).2) he.symm)

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Block.repeat_ratio
#print axioms FHTransfer.Obstruction.Block.copies
#print axioms FHTransfer.Obstruction.Block.peer
