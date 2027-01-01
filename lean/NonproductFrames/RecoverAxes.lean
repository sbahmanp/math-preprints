import Abundant

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example



variable {G H : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]
variable {A : G → ℂ} {D : H → ℂ} {e : Site G ≃ Site H}

omit [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [DecidableEq H] in
def induced (e : Site G ≃ Site H) (x : G) : H := (e (x,false)).1

variable {b : Bool}

lemma Tracks.project (hc : Tracks b A D e) (hr : Recurrent A) (hd : Clear D)
    (x : Site G) : induced e x.1=(e x).1 := by
  rcases x with ⟨x,_|_⟩
  · rfl
  have ht := congrArg Prod.fst (hc.twins hr hd (x,true))
  exact ht

theorem Tracks.descend (hc : Tracks b A D e) (hr : Recurrent A) (hd : Clear D) :
    ∃ f : G ≃ H, (∀ x, f x.1=(e x).1) ∧ ∀ x y : G, x≠y →
      shade (A (x-y))=shade (D (f x-f y)) := by
  have hi : Function.Injective (induced e) := by
    intro x y h
    by_contra hxy
    exact hc.distinct hr hd (x:=(x,false)) (y:=(y,false)) hxy h
  have hs : Function.Surjective (induced e) := by
    intro y
    obtain ⟨x,hx⟩ := e.surjective (y,false)
    exact ⟨x.1,(hc.project hr hd x).trans (congrArg Prod.fst hx)⟩
  refine ⟨Equiv.ofBijective (induced e) ⟨hi,hs⟩,hc.project hr hd,?_⟩
  intro x y hxy
  exact hc.value hr hd (x:=(x,false)) (y:=(y,false)) hxy

theorem Moves.descend (hc : Moves (sheet A) (sheet D) e) (hr : Recurrent A) (hd : Clear D) :
    ∃ f : G ≃ H, (∀ x, f x.1=(e x).1) ∧ ∀ x y : G, x≠y →
      shade (A (x-y))=shade (D (f x-f y)) := by
  exact hc.tracks.descend hr hd

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G}
    {p : Point}
variable {P Q : Type} [AddCommGroup P] [Fintype P] [DecidableEq P]
    [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {U : Kernel P} {V : Kernel Q}

def InducedIso (K : Kernel F) (L : Kernel G) (U : Kernel P) (V : Kernel Q)
    (p : Point) (f : (F × G) ≃ (P × Q)) :=
  ∀ x y : F × G, x≠y →
    shade (tile K L (gridA p) (x-y))=shade (tile U V (gridA p) (f x-f y))

lemma axial_label (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p))
    {x : F × G} {y : P × Q} (h : x≠0) (g : y≠0) (hx : x.1=0 ∨ x.2=0)
    (he : shade (tile K L (gridA p) x)=shade (tile U V (gridA p) y)) :
    (x.1=0 ↔ y.1=0) ∧ (x.2=0 ↔ y.2=0) ∧
      tile K L (gridA p) x=tile U V (gridA p) y := by
  obtain ⟨i,hi,ht,hw⟩ := colors hk hl p x h
  obtain ⟨j,hj,ht',hw'⟩ := colors hu hv p y g
  have h1 : i.val<4 := by
    rcases hx with a|a
    · exact (hw.mpr a).2
    exact (ht.mpr a).trans (by decide)
  rw [hi,hj] at he
  have hh := shade_axial hs h1 he
  subst j
  exact ⟨hw.symm.trans hw',ht.symm.trans ht',hi.trans hj.symm⟩

variable {f : (F × G) ≃ (P × Q)}

theorem InducedIso.axis (hf : InducedIso K L U V p f)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p))
    {x y : F × G} (hx : x.1=y.1 ∨ x.2=y.2) :
    (x.1=y.1 ↔ (f x).1=(f y).1) ∧ (x.2=y.2 ↔ (f x).2=(f y).2) ∧
      tile K L (gridA p) (x-y)=tile U V (gridA p) (f x-f y) := by
  by_cases hxy : x=y
  · subst y;simp [hollow]
  have h1 : (x-y).1=0 ∨ (x-y).2=0 := by simpa [sub_eq_zero] using hx
  simpa only [Prod.fst_sub,Prod.snd_sub,sub_eq_zero] using
    axial_label hk hl hu hv hs (sub_ne_zero.mpr hxy)
      (sub_ne_zero.mpr (f.injective.ne hxy)) h1 (hf x y hxy)

theorem InducedIso.split (hf : InducedIso K L U V p f)
    (hk : alternating K.p) (hl : alternating L.p)
    (hu : alternating U.p) (hv : alternating V.p) (hs : Separated (palette p)) :
    ∃ (g : F ≃ P) (k : G ≃ Q), ∀ x, f x=(g x.1,k x.2) := by
  let g : F → P := fun x => (f (x,0)).1
  let k : G → Q := fun y => (f (0,y)).2
  have e (x : F × G) : f x=(g x.1,k x.2) := Prod.ext
    ((hf.axis hk hl hu hv hs (x:=x) (y:=(x.1,0)) (Or.inl rfl)).1.mp rfl)
    ((hf.axis hk hl hu hv hs (x:=x) (y:=(0,x.2)) (Or.inr rfl)).2.1.mp rfl)
  have ig : Function.Injective g := fun x y h =>
    (hf.axis hk hl hu hv hs (x:=(x,0)) (y:=(y,0)) (Or.inr rfl)).1.mpr h
  have ik : Function.Injective k := fun x y h =>
    (hf.axis hk hl hu hv hs (x:=(0,x)) (y:=(0,y)) (Or.inl rfl)).2.1.mpr h
  have sg : Function.Surjective g := by
    intro w
    obtain ⟨x,h⟩ := f.surjective (w,0)
    exact ⟨x.1,congrArg Prod.fst ((e x).symm.trans h)⟩
  have sk : Function.Surjective k := by
    intro w
    obtain ⟨x,h⟩ := f.surjective (0,w)
    exact ⟨x.2,congrArg Prod.snd ((e x).symm.trans h)⟩
  exact ⟨Equiv.ofBijective g ⟨ig,sg⟩,Equiv.ofBijective k ⟨ik,sk⟩,e⟩

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.Tracks.project
#print axioms FHTransfer.Recognition.Tracks.descend
#print axioms FHTransfer.Recognition.axial_label
#print axioms FHTransfer.Recognition.InducedIso.axis
#print axioms FHTransfer.Recognition.InducedIso.split
#print axioms FHTransfer.Recognition.Moves.descend
