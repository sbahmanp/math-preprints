import CoreReject

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew
open FHTransfer.Obstruction FHTransfer.Validation.Example

variable {T U : Type} {B : T → T → ℂ} {E : U → U → ℂ}

/-- At a fixed pair all third-vertex values repeat, and their real parts
have constant magnitude. This condition is switching-invariant. -/
structure FlatPair (B : T → T → ℂ) (x y : T) : Prop where
  ne : x≠y
  more : ∀ z, x≠z → y≠z → ∃ w, x≠w ∧ y≠w ∧ z≠w ∧ tri B x y z=tri B x y w
  flat : ∃ a : ℝ, ∀ z, x≠z → y≠z → |(tri B x y z).re|=a

theorem FlatPair.push {x y : T} {e : T ≃ U} (h : FlatPair B x y)
    (hc : Moves B E e) : FlatPair E (e x) (e y) := by
  refine ⟨e.injective.ne h.ne,?_,?_⟩
  · intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    intro hx hy
    obtain ⟨w,h1,h2,h3,he⟩ := h.more z (e.injective.ne_iff.mp hx) (e.injective.ne_iff.mp hy)
    exact ⟨e w,e.injective.ne h1,e.injective.ne h2,e.injective.ne h3,by rwa [←hc.triangle,←hc.triangle]⟩
  obtain ⟨a,ha⟩ := h.flat
  refine ⟨a,?_⟩
  intro z
  obtain ⟨z,rfl⟩ := e.surjective z
  intro hx hy
  rw [←hc.triangle]
  exact ha z (e.injective.ne_iff.mp hx) (e.injective.ne_iff.mp hy)

variable {H : Type} [AddCommGroup H] [DecidableEq H] {A : H → ℂ}

lemma FlatPair.twinned {x y : Site H} (h : FlatPair (sheet A) x y) (hd : Clear A) :
    y=twin x := by
  apply same_site h.ne
  by_contra he
  obtain ⟨w,hx,hy,hw,ht⟩ := h.more (twin x) (twin_ne_self x).symm
    (fun hy => he (show (twin x).1=y.1 from congrArg Prod.fst hy.symm))
  exact hw (exceptional hd he hx hy ht).symm

lemma FlatPair.height {x y : Site H} (h : FlatPair (sheet A) x y) (hd : Clear A) :
    ∃ a : ℝ, ∀ t : H, t≠0 → |shade (A t)|=a := by
  obtain ⟨a,ha⟩ := h.flat
  have ht := h.twinned hd
  subst y
  refine ⟨a,?_⟩
  intro t ht
  let z : Site H := (x.1-t,false)
  have hz : x.1≠z.1 := by
    intro h
    apply ht
    calc
      t=x.1-z.1 := (sub_sub_cancel _ _).symm
      _=0 := sub_eq_zero.mpr h
  have hm := ha z (fun a => hz (congrArg Prod.fst a)) (fun a => hz (show (twin x).1=z.1 from congrArg Prod.fst a))
  rw [tri_value hz] at hm
  simpa [z] using hm

omit [DecidableEq H] in
lemma shaded_inverse (ha : reflected A=A) (x : H) :
    shade (A (-x))= -shade (A x) := by
  rw [←refl_entry ha]
  unfold shade
  rw [←map_mul,Complex.conj_im]

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point}

lemma distinct_axes (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) {x y : F × G}
    (hx : x≠0) (hy : y≠0) (ha : x.1=0 ∨ x.2=0)
    (he : |shade (tile K L (gridA p) x)|=|shade (tile K L (gridA p) y)|) :
    (x.1=0 ↔ y.1=0) ∧ (x.2=0 ↔ y.2=0) := by
  rcases abs_eq_abs.mp he with h|h
  · obtain ⟨a,b,_⟩ := axial_label hk hl hk hl hs hx hy ha h
    exact ⟨a,b⟩
  rw [←shaded_inverse (tile_star K L _) y] at h
  obtain ⟨a,b,_⟩ := axial_label hk hl hk hl hs hx (neg_ne_zero.mpr hy) ha h
  simpa using And.intro a b

theorem no_flat_pair [Nontrivial F] [Nontrivial G]
    (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) (x y : Site (F × G)) :
    ¬FlatPair (sheet (tile K L (gridA p))) x y := by
  intro hp
  obtain ⟨a,ha⟩ := hp.height (palette_clear hk hl hs)
  obtain ⟨u,hu⟩ := exists_ne (0:F)
  obtain ⟨v,hv⟩ := exists_ne (0:G)
  have hx : (u,(0:G))≠0 := by simp [hu]
  have hy : ((0:F),v)≠0 := by simp [hv]
  have ex := distinct_axes hk hl hs hx hy (Or.inr rfl) ((ha _ hx).trans (ha _ hy).symm)
  exact hu (ex.1.mpr rfl)

theorem reject_flat [Nontrivial F] [Nontrivial G]
    (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) {x y : T} (hp : FlatPair B x y) :
    ¬Congruent (sheet (tile K L (gridA p))) B := by
  intro hc
  obtain ⟨e,he⟩ := hc.symm
  exact no_flat_pair hk hl hs _ _ (hp.push he)

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.FlatPair.push
#print axioms FHTransfer.Recognition.FlatPair.twinned
#print axioms FHTransfer.Recognition.FlatPair.height
#print axioms FHTransfer.Recognition.shaded_inverse
#print axioms FHTransfer.Recognition.distinct_axes
#print axioms FHTransfer.Recognition.no_flat_pair
#print axioms FHTransfer.Recognition.reject_flat
