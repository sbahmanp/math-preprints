import Matched

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {C : Type} {A : G → ℂ} {e : Site G ≃ Bool × C}

lemma parity_pairing [Fintype C] (f : C → C) (hi : Function.Involutive f)
    (hn : ∀ i, f i≠i) : 2∣Fintype.card C := by
  let t := Fintype.equivFin C
  let w (i : C) : ℕ := if t i<t (f i) then 1 else 0
  have hw (i : C) : w i+w (f i)=1 := by
    have he : t i≠t (f i) := fun hh => hn i (t.injective hh.symm)
    rcases lt_or_gt_of_ne he with h|h
    · simp [w,hi i,h,not_lt.mpr h.le]
    simp [w,hi i,h,not_lt.mpr h.le]
  let u : C ≃ C := ⟨f,f,hi,hi⟩
  have hsum : (∑ i,w (f i))=∑ i,w i := Fintype.sum_equiv u _ _ (fun _ => rfl)
  refine ⟨∑ i,w i,?_⟩
  calc
    _ = ∑ i : C,(w i+w (f i)) := by simp [hw]
    _ = _ := by rw [Finset.sum_add_distrib,hsum,two_mul]

lemma Balanced.match_all [Fintype C] (h : Balanced A e) (ha : Clear A)
    (ho : ¬2∣Fintype.card C) (i : C) : twin (leftHalf e i)=rightHalf e i := by
  by_contra hn
  have no (j : C) : twin (leftHalf e j)≠rightHalf e j := fun hh => hn (h.propagate ha hh i)
  let f (j : C) := (e (twin (leftHalf e j))).2
  have hf (j : C) : twin (leftHalf e j)=leftHalf e (f j) ∨
      twin (leftHalf e j)=rightHalf e (f j) := by
    have aux (a : Site G) : a=leftHalf e (e a).2 ∨ a=rightHalf e (e a).2 := by
      rcases hh : (e a).1 with _|_
      · left; apply e.injective; simp [leftHalf,←hh]
      right; apply e.injective; simp [rightHalf,←hh]
    exact aux _
  have hne (j : C) : f j≠j := by
    intro hx
    have hh := hf j
    rw [hx] at hh
    exact hh.elim (twin_ne_self _) (no j)
  apply ho
  apply parity_pairing f _ hne
  intro j
  change (e (twin (leftHalf e (f j)))).2=j
  rcases hf j with hx|hx
  · rw [←hx,twin_involutive,leftHalf,e.apply_symm_apply]
  rw [h.mirror ha (hne j).symm hx,rightHalf,e.apply_symm_apply]

def orientation (x : Site G) : ℂ := if x.2 then -1 else 1

omit [AddCommGroup G] [DecidableEq G] in
lemma orientation_square (x : Site G) : orientation x^2=1 := by unfold orientation; split <;> norm_num

lemma matched_diag (A : G → ℂ) (x : Site G) :
    sheet A x (twin x)*sheet A x (twin x)= -1 := by
  rcases x with ⟨_,_|_⟩ <;> simp [sheet,twin]

lemma Clear.matched_pair (ha : Clear A) {x y : Site G} (hxy : x≠y) (hne : x≠twin y) :
    sheet A x (twin y)*sheet A y (twin x)=orientation x*orientation y := by
  have he : x.1≠y.1 := by
    rcases x with ⟨_,_|_⟩ <;> rcases y with ⟨_,_|_⟩ <;> simp_all [twin]
  have hx := ha.unit (x.1-y.1) (sub_ne_zero.mpr he)
  have hh : A (y.1-x.1)=conj (A (x.1-y.1)) := by rw [refl_entry ha.herm,neg_sub]
  have nm : A (x.1-y.1)*conj (A (x.1-y.1))=1 := by rw [Complex.mul_conj',hx]; norm_num
  have mn : conj (A (x.1-y.1))*A (x.1-y.1)=1 := (mul_comm ..).trans nm
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩ <;> simp only at *
  all_goals simp [sheet,twin,orientation,he,he.symm,hh,nm,mn]

lemma Balanced.three (h : Balanced A e) (i j k : C) :
    (crossHalf A e i j*crossHalf A e j i)*(crossHalf A e j k*crossHalf A e k j)*
      (crossHalf A e k i*crossHalf A e i k)=
    (crossHalf A e i i*crossHalf A e i i)*(crossHalf A e j j*crossHalf A e j j)*
      (crossHalf A e k k*crossHalf A e k k) := by
  obtain ⟨w,s,t⟩ := h
  rw [t i j,t j k,t k i,t i i,t j j,t k k]
  ring

theorem Clear.no_balance [Fintype C] (ha : Clear A) (hn : 1<Fintype.card C)
    (ho : ¬2∣Fintype.card C) (e : Site G ≃ Bool × C) : ¬Balanced A e := by
  intro h
  have ht := h.match_all ha ho
  have d (i : C) : crossHalf A e i i*crossHalf A e i i= -1 := by
    rw [crossHalf,←ht,matched_diag]
  have a (i j : C) (hij : i≠j) :
      crossHalf A e i j*crossHalf A e j i=orientation (leftHalf e i)*orientation (leftHalf e j) := by
    unfold crossHalf
    rw [←ht j,←ht i]
    exact ha.matched_pair (by simp [leftHalf,hij]) (by rw [ht]; exact halves_disjoint e i j)
  let t := (Fintype.equivFin C).symm
  let i := t ⟨0,by omega⟩
  let j := t ⟨1,by omega⟩
  let k := t ⟨2,by omega⟩
  have hij : i≠j := by simp [i,j,Fin.ext_iff]
  have hjk : j≠k := by simp [j,k,Fin.ext_iff]
  have hki : k≠i := by simp [k,i,Fin.ext_iff]
  have he := h.three i j k
  rw [d,d,d,a i j hij,a j k hjk,a k i hki] at he
  have bad : (1:ℂ)= -1 := by
    calc
      _ = orientation (leftHalf e i)^2 * orientation (leftHalf e j)^2 *
          orientation (leftHalf e k)^2 := by simp [orientation_square]
      _ = _ := by linear_combination he
  norm_num at bad

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.parity_pairing
#print axioms FHTransfer.Obstruction.Balanced.match_all
#print axioms FHTransfer.Obstruction.orientation_square
#print axioms FHTransfer.Obstruction.matched_diag
#print axioms FHTransfer.Obstruction.Clear.matched_pair
#print axioms FHTransfer.Obstruction.Balanced.three
#print axioms FHTransfer.Obstruction.Clear.no_balance
