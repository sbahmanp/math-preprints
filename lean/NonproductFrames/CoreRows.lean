import RecoverAxes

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

/-- In the core normalized at v, row x has no other row sharing
an off-diagonal entry in a common third column. -/
def Isolated (B : T → T → ℂ) (v x : T) :=
  x≠v ∧ ∀ y w, x≠y → v≠y → x≠w → y≠w →
    tri B x y v=tri B x y w → v=w

lemma Isolated.transport {v x : T} {e : T ≃ U} (hi : Isolated B v x)
    (hc : ∀ a b c d, tri E (e a) (e b) (e c)=tri E (e a) (e b) (e d) →
                    tri B a b c=tri B a b d) :
    Isolated E (e v) (e x) := by
  refine ⟨e.injective.ne hi.1,?_⟩
  intro y w
  obtain ⟨y,rfl⟩ := e.surjective y
  obtain ⟨w,rfl⟩ := e.surjective w
  intro hxy hvy hxw hyw ht
  exact congrArg e (hi.2 y w (e.injective.ne_iff.mp hxy)
    (e.injective.ne_iff.mp hvy) (e.injective.ne_iff.mp hxw)
    (e.injective.ne_iff.mp hyw) (hc _ _ _ _ ht))

variable {G H : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]
variable {A : G → ℂ} {D : H → ℂ} {e : Site G ≃ Site H}
variable {b : Bool}

theorem isolated_twin (ha : Clear A) (v : Site G) :
    Isolated (sheet A) v (twin v) := by
  refine ⟨twin_ne_self _,?_⟩
  intro y w hxy hvy hxw hyw he
  have h : (twin v).1≠y.1 := fun h => hxy (same_site hvy h).symm
  have hi := exceptional ha h hxw hyw (by rwa [twin_involutive])
  exact (hi.trans (twin_involutive _)).symm

lemma reflected_rectangle (ha : Clear A) (x y v : G) (i j : Bool)
    (hx : x≠v) (hy : y≠v) :
    tri (sheet A) (x,i) (y,i) (v,j)=
      tri (sheet A) (x,i) (y,i) (x+y-v,j) := by
  have hx' : x≠x+y-v := by
    intro h
    exact hy (add_left_cancel (show x+y=x+v from (sub_eq_iff_eq_add.mp h.symm)))
  have hy' : y≠x+y-v := by
    intro h
    exact hx (add_left_cancel (show y+x=y+v by rw [add_comm y,sub_eq_iff_eq_add.mp h.symm]))
  have h1 : x-(x+y-v)= -(y-v) := by abel
  have h2 : y-(x+y-v)= -(x-v) := by abel
  have rev (a : G) : A (v-a)=conj (A (a-v)) := by rw [refl_entry ha.herm,neg_sub]
  cases i <;> cases j <;> simp [tri,Obstruction.ratio,sheet,hx,hy,hx',hy',h1,h2,rev,mul_comm]

omit [AddCommGroup G] in
lemma fourth_point [Fintype G] (hc : 4≤Fintype.card G) (x y z : G) :
    ∃ w, w≠x ∧ w≠y ∧ w≠z := by
  by_contra! he
  have hs : (Finset.univ : Finset G)⊆{x,y,z} := by
    intro w _
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases a : w=x
    · exact Or.inl a
    by_cases b : w=y
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (he w a b))
  have ht := Finset.card_le_card hs
  have h1 := Finset.card_insert_le x {y,z}
  have h2 := Finset.card_insert_le y {z}
  rw [Finset.card_singleton] at h2
  rw [Finset.card_univ] at ht
  omega

/-- The unique isolated row is intrinsic to the signature even if
the phase labels have multiplicity one. -/
theorem isolated_iff [Fintype G] (hc : 4≤Fintype.card G) (ha : Clear A)
    (v x : Site G) : Isolated (sheet A) v x ↔ x=twin v := by
  constructor
  · intro hi
    apply same_site hi.1.symm
    by_contra h
    obtain ⟨y,hy,hv,hw⟩ := fourth_point hc x.1 v.1 (v.1+v.1-x.1)
    have hx' : x.1≠x.1+y-v.1 := by
      intro he
      exact hv (add_left_cancel (sub_eq_iff_eq_add.mp he.symm))
    have hy' : y≠x.1+y-v.1 := by
      intro he
      exact h (add_left_cancel (show y+v.1=y+x.1 by rw [←sub_eq_iff_eq_add.mp he.symm,add_comm x.1]))
    have e' := hi.2 (y,x.2) (x.1+y-v.1,v.2)
      (fun a => hy (congrArg Prod.fst a.symm)) (fun a => hv (congrArg Prod.fst a.symm))
      (fun a => hx' (congrArg Prod.fst a)) (fun a => hy' (congrArg Prod.fst a))
      (reflected_rectangle ha x.1 y v.1 x.2 v.2 (Ne.symm h) hv)
    apply hw
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (show x.1+y-v.1=v.1 from congrArg Prod.fst e'.symm)
  rintro rfl
  exact isolated_twin ha v

theorem Tracks.partner [Fintype H] (hc : Tracks b A D e)
    (hh : 4≤Fintype.card H) (ha : Clear A) (hd : Clear D)
    (x : Site G) : e (twin x)=twin (e x) := by
  apply (isolated_iff hh hd _ _).mp
  refine (isolated_twin ha x).transport ?_
  intro u v w z h
  rw [hc u v w,hc u v z,h]

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.Isolated.transport
#print axioms FHTransfer.Recognition.isolated_twin
#print axioms FHTransfer.Recognition.reflected_rectangle
#print axioms FHTransfer.Recognition.fourth_point
#print axioms FHTransfer.Recognition.isolated_iff
#print axioms FHTransfer.Recognition.Tracks.partner
