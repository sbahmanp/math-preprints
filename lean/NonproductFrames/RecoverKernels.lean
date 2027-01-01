import RecoverAxes

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example


variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
    {p : Point}
variable {P Q : Type} [AddCommGroup P] [Fintype P] [DecidableEq P]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {U : Kernel P} {V : Kernel Q}

/-- An isomorphism of the corresponding directed tournaments.
No additivity of the relabeling is assumed. -/
def Carries (K : Kernel F) (U : Kernel P) (g : F ≃ P) :=
  ∀ x y, K.p (x-y)=U.p (g x-g y)

lemma axial_nonzero (hs : Separated (palette p)) : (p 1:ℂ)≠0 ∧ (p 3:ℂ)≠0 := by
  constructor
  · intro h
    have he : (0:Fin 8)=1 := hs.minus _ _ (by decide) (by simp [palette,h])
    exact (by decide : (0:Fin 8)≠1) he
  intro h
  have he : (2:Fin 8)=3 := hs.minus _ _ (by decide) (by simp [palette,h])
  exact (by decide : (2:Fin 8)≠3) he

variable {f : (F × G) ≃ (P × Q)}

theorem InducedIso.carries (hf : InducedIso K L U V p f)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p))
    {g : F ≃ P} {k : G ≃ Q} (he : ∀ x, f x=(g x.1,k x.2)) :
    Carries K U g ∧ Carries L V k := by
  obtain ⟨ha,hb⟩ := axial_nonzero hs
  constructor
  · intro x y
    by_cases hxy : x=y
    · subst y;simp [K.zero,U.zero]
    have ht := (hf.axis hk hl hu hv hs (x:=(x,0)) (y:=(y,0)) (Or.inr rfl)).2.2
    simp only [he,Prod.mk_sub_mk,sub_self] at ht
    rw [first_value K L _ (sub_ne_zero.mpr hxy),first_value U V _ (sub_ne_zero.mpr
      (g.injective.ne hxy))] at ht
    exact mul_left_cancel₀ ha (add_left_cancel ht)
  intro x y
  by_cases hxy : x=y
  · subst y;simp [L.zero,V.zero]
  have ht := (hf.axis hk hl hu hv hs (x:=(0,x)) (y:=(0,y)) (Or.inl rfl)).2.2
  simp only [he,Prod.mk_sub_mk,sub_self] at ht
  rw [second_value K L _ (sub_ne_zero.mpr hxy),second_value U V _ (sub_ne_zero.mpr
    (k.injective.ne hxy))] at ht
  exact mul_left_cancel₀ hb (add_left_cancel ht)

theorem Carries.tiles {g : F ≃ P} {k : G ≃ Q} (h : Carries K U g) (h' : Carries L V k)
    (p : Point) (x y : F × G) :
    tile K L (gridA p) (x-y)=tile U V (gridA p) ((g x.1,k x.2)-(g y.1,k y.2)) := by
  rcases x with ⟨i,a⟩;rcases y with ⟨j,b⟩
  simp only [Prod.mk_sub_mk]
  by_cases hij : i=j
  · subst j; rw [sub_self,sub_self]
    by_cases hab : a=b
    · subst b;rw [sub_self,sub_self]; exact (hollow K L p).trans (hollow U V p).symm
    rw [second_value K L _ (sub_ne_zero.mpr hab),
      second_value U V _ (sub_ne_zero.mpr (k.injective.ne hab)),h' a b]
  by_cases hab : a=b
  · subst b;rw [sub_self,sub_self]
    rw [first_value K L _ (sub_ne_zero.mpr hij),
      first_value U V _ (sub_ne_zero.mpr (g.injective.ne hij)),h i j]
  rw [outer_value K L _ (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hab),
    outer_value U V _ (sub_ne_zero.mpr (g.injective.ne hij)) (sub_ne_zero.mpr
      (k.injective.ne hab)),h i j,h' a b]

theorem Carries.congruent {g : F ≃ P} {k : G ≃ Q} (h : Carries K U g) (h' : Carries L V k)
    (p : Point) : Congruent (sheet (tile K L (gridA p))) (sheet (tile U V (gridA p))) := by
  let f := Equiv.prodCongr g k
  let e := Equiv.prodCongr f (Equiv.refl Bool)
  refine ⟨e,fun _ => 1,fun _ => norm_one,?_⟩
  intro x y
  have ht : tile K L (gridA p) (x.1-y.1)=tile U V (gridA p) (f x.1-f y.1) := h.tiles h' p x.1 y.1
  rw [one_mul,map_one,mul_one]
  change sheet _ x y=sheet _ (f x.1,x.2) (f y.1,y.2)
  simp only [sheet,ht,f.injective.eq_iff]

/-- For fixed separated phases switching equivalence recovers both input
tournaments, even if the underlying groups are not specified in advance. -/
theorem recognize (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p))
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G) :
    Congruent (sheet (tile K L (gridA p))) (sheet (tile U V (gridA p))) ↔
    (∃ g : F ≃ P, Carries K U g) ∧ (∃ k : G ≃ Q, Carries L V k) := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨w,_,hw⟩ := he.descend (all_recurrent hk hl hm hn) (palette_clear hu hv hs)
    have hf : InducedIso K L U V p w := hw
    obtain ⟨g,k,ht⟩ := hf.split hk hl hu hv hs
    obtain ⟨hg,hk'⟩ := hf.carries hk hl hu hv hs ht
    exact ⟨⟨g,hg⟩,⟨k,hk'⟩⟩
  rintro ⟨⟨g,hg⟩,⟨k,hk'⟩⟩
  exact hg.congruent hk' p

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.axial_nonzero
#print axioms FHTransfer.Recognition.InducedIso.carries
#print axioms FHTransfer.Recognition.Carries.tiles
#print axioms FHTransfer.Recognition.Carries.congruent
#print axioms FHTransfer.Recognition.recognize
