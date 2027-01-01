import TwinParity
import Witness497

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {C : Type} {A : G → ℂ} {e : Site G ≃ Bool × C}

variable {R T : Type}

/-- A common off-diagonal block up to unit scalars, after arbitrary relabeling and switching.
    Neither the diagonal blocks nor the two cardinalities are constrained here. -/
def Template (B : T → T → ℂ) (f : T ≃ R × C) : Prop :=
  ∃ (s : R → R → ℂ) (h : C → C → ℂ) (a : T → ℂ),
    (∀ i j, i≠j → ‖s i j‖=1) ∧ (∀ x, ‖a x‖=1) ∧
    ∀ x z, (f x).1 ≠ (f z).1 → B x z=a x*s (f x).1 (f z).1*h (f x).2 (f z).2*conj (a z)

def NoTemplate (B : T → T → ℂ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] (f : T ≃ U × V),
    1<Fintype.card U → 1<Fintype.card V → ¬Template B f

lemma Template.reindex {B : T → T → ℂ} {f : T ≃ R × C} (p : Template B f) (r : R ≃ Bool) :
    Template B (f.trans (Equiv.prodCongr r (Equiv.refl C))) := by
  obtain ⟨s,h,a,hs,ha,hb⟩ := p
  refine ⟨fun i j => s (r.symm i) (r.symm j),h,a,?_,ha,?_⟩
  · intro i j hij
    exact hs _ _ (fun he => hij (r.symm.injective he))
  intro x y hxy
  change r (f x).1≠r (f y).1 at hxy
  change B x y=a x*s (r.symm (r (f x).1)) (r.symm (r (f y).1))*h (f x).2 (f y).2*conj (a y)
  rw [r.symm_apply_apply,r.symm_apply_apply]
  exact hb x y (fun he => hxy (congrArg r he))

lemma NoTemplate.relabel {W : Type} {B : T → T → ℂ} (p : NoTemplate B) (q : W ≃ T) :
    NoTemplate (fun i j => B (q i) (q j)) := by
  rintro U V _ _ f hu hv ⟨s,h,a,hs,ha,hb⟩
  apply p U V (q.symm.trans f) hu hv
  refine ⟨s,h,a ∘ q.symm,hs,fun x => ha _,?_⟩
  intro x z hx
  have hh := hb (q.symm x) (q.symm z) hx
  simp only [q.apply_symm_apply] at hh
  exact hh

def crossEntry (B : T → T → ℂ) (g : T ≃ Bool × C) (i j : C) : ℂ :=
  B (g.symm (false,i)) (g.symm (true,j))

def crossPair (B : T → T → ℂ) (g : T ≃ Bool × C) (i j : C) : ℂ :=
  crossEntry B g i j * crossEntry B g j i

variable {B : T → T → ℂ} {g : T ≃ Bool × C}

lemma Template.rank_one (p : Template B g)
    (hu : ∀ x y, x≠y → ‖B x y‖=1)
    (hh : ∀ x y, conj (B x y)=B y x) :
    ∃ (w : C → ℂ) (v : ℂ), ∀ i j, crossPair B g i j=v*w i*w j := by
  obtain ⟨s,h,a,hs,ha,hb⟩ := p
  have xy (i j : C) : crossEntry B g i j=
      a (g.symm (false,i))*s false true*h i j*conj (a (g.symm (true,j))) := by
    have ht := hb (g.symm (false,i)) (g.symm (true,j)) (by simp)
    simpa [crossEntry] using ht
  have yx (i j : C) : B (g.symm (true,i)) (g.symm (false,j))=
      a (g.symm (true,i))*s true false*h i j*conj (a (g.symm (false,j))) := by
    have ht := hb (g.symm (true,i)) (g.symm (false,j)) (by simp)
    simpa using ht
  have normh (i j : C) : ‖h i j‖=1 := by
    have ht : ‖crossEntry B g i j‖=1 := hu _ _ (show g.symm (false,i)≠g.symm (true,j) by simp)
    rw [xy] at ht
    simpa [norm_mul,ha,hs false true (by decide)] using ht
  refine ⟨fun i => a (g.symm (false,i))*conj (a (g.symm (true,i))),s false true*conj (s true false),?_⟩
  intro i j
  have hn : h i j*conj (h i j)=1 := by rw [Complex.mul_conj',normh]; norm_num
  have he : crossEntry B g j i=conj (B (g.symm (true,i)) (g.symm (false,j))) :=
    (hh _ _).symm
  rw [crossPair,he,xy,yx]
  simp only [map_mul,starRingEnd_self_apply]
  linear_combination a (g.symm (false,i)) * s false true * conj (a (g.symm (true,j))) *
    conj (a (g.symm (true,i))) * conj (s true false) * a (g.symm (false,j)) * hn

theorem full_obstruction [Fintype G] (ha : Clear A) (hc : Conference (twoSheet A))
    (hp : Primitive (sheet A)) : NoTemplate (sheet A) := by
  intro U V _ _ f hu hv h
  by_cases he : 2<Fintype.card U ∨ 2∣Fintype.card V
  · exact hp U V f ⟨hu,hv,he,h⟩
  have hc2 : Fintype.card U=Fintype.card Bool := by rw [Fintype.card_bool]; omega
  let r := Fintype.equivOfCardEq hc2
  exact ha.no_balance hv (fun hh => he (Or.inr hh)) _
    ((h.reindex r).rank_one hc.unit hc.herm)

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.Template.reindex
#print axioms FHTransfer.Obstruction.NoTemplate.relabel
#print axioms FHTransfer.Obstruction.Template.rank_one
#print axioms FHTransfer.Obstruction.full_obstruction
