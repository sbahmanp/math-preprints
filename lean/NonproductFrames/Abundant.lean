import Recover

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

lemma second_sign (hk : alternating K.p) (hm : 4≤Fintype.card F) {x : F} (hx : x≠0) :
    ∃ y, y≠0 ∧ x≠y ∧ K.p x=K.p y := by
  classical
  have hs : ∃ y : F, y∉({0,x,-x} : Finset F) := by
    by_contra! he
    have h : (Finset.univ : Finset F)⊆{0,x,-x} := fun i _ => he i
    have ht := Finset.card_le_card h
    have h1 := Finset.card_insert_le (0:F) {x,-x}
    have h2 := Finset.card_insert_le x {-x}
    rw [Finset.card_singleton] at h2
    rw [Finset.card_univ] at ht
    omega
  obtain ⟨y,hy⟩ := hs
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  by_cases he : K.p x=K.p y
  · exact ⟨y,hy.1,Ne.symm hy.2.1,he⟩
  refine ⟨-y,neg_ne_zero.mpr hy.1,fun h => hy.2.2 (by rw [h,neg_neg]),?_⟩
  rw [hk]
  rcases signs hk _ hx with h|h <;> rcases signs hk _ hy.1 with g|g <;> simp_all

lemma all_recurrent (hk : alternating K.p) (hl : alternating L.p)
    (hm : 4≤Fintype.card F) (hn : 4≤Fintype.card G) :
    Recurrent (tile K L (gridA p)) := by
  rintro ⟨x,y⟩ hu
  by_cases hx : x=0
  · subst x
    have hy : y≠0 := fun h => hu (by rw [h]; rfl)
    obtain ⟨v,hv,he,hg⟩ := second_sign hl hn hy
    refine ⟨(0,v),by simp [hv],by simp [he],?_⟩
    rw [second_value K L _ hy,second_value K L _ hv,hg]
  obtain ⟨u,hv,he,hg⟩ := second_sign hk hm hx
  refine ⟨(u,y),by simp [hv],by simp [he],?_⟩
  by_cases hy : y=0
  · subst y;rw [first_value K L _ hx,first_value K L _ hv,hg]
  rw [outer_value K L _ hx hy,outer_value K L _ hv hy,hg]

lemma palette_clear (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) : Clear (tile K L (gridA p)) := by
  have ha : Painted (tile K L (gridA p)) (palette p) := by
    intro u hu
    obtain ⟨i,hi,_⟩ := colors hk hl p u hu
    exact ⟨i,hi⟩
  exact ha.clear (tile_star K L _) hs

lemma shade_axial {v : Fin 8 → ℂ} (hs : Separated v) {i j : Fin 8} (hi : i.val<4)
    (he : shade (v i)=shade (v j)) : i=j := by
  let a := v i*v i
  let b := v j*v j
  change a.im=b.im at he
  have ha : a.re^2+a.im^2=1 := by
    rw [sq,sq,←Complex.normSq_apply,←Complex.sq_norm];simp [a,hs.unit]
  have hb : b.re^2+b.im^2=1 := by
    rw [sq,sq,←Complex.normSq_apply,←Complex.sq_norm];simp [b,hs.unit]
  rw [he] at ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel (ha.trans hb.symm)) with h|h
  · exact hs.minus i j hi (Complex.ext h he)
  apply False.elim
  apply hs.plus i (flip j) hi
  rw [←hs.closed,←map_mul]
  change a= -conj b
  apply Complex.ext <;> simp [he,h]

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.second_sign
#print axioms FHTransfer.Recognition.all_recurrent
#print axioms FHTransfer.Recognition.palette_clear
#print axioms FHTransfer.Recognition.shade_axial
