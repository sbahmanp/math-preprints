import TradeBound

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T] [DecidableEq T]
variable {X Y : Matrix T T ℂ} {m : Equiv.Perm T}

structure Matching (X Y : Matrix T T ℂ) (m : Equiv.Perm T) : Prop where
  back : ∀ i, m (m i)=i
  free : ∀ i, m i≠i
  edges : ∀ i j, X i j≠Y i j ↔ j=m i

lemma unique_columns (hx : Conference X) (hy : Conference Y) (hd : X≠Y)
    (h : distance X Y≤Fintype.card T) (r : T) :
    ∃! j, X r j≠Y r j := by
  obtain ⟨i,hi,hm⟩ := least_support hd
  have hp := Finset.card_pos.mpr (affected.mp hi)
  have he := (conference_row hx hy hi).trans ((lower_count hm).trans h)
  have he' := conference_row hx hy hi
  have hb : (changes X Y i).card=1 := by omega
  rw [hb,mul_one] at he'
  have hall : active X Y=Finset.univ := Finset.eq_univ_of_card _ (by
    have hj := Finset.card_le_univ (active X Y)
    omega)
  have hl (j : T) (_ : j∈Finset.univ) : 1≤(changes X Y j).card := by
    rw [←hb]
    exact hm _ (by rw [hall];simp)
  have h1 : (changes X Y r).card=1 := by
    by_contra hn
    have hs : (∑ _j : T, (1:ℕ))<distance X Y := by
      exact Finset.sum_lt_sum hl ⟨r,Finset.mem_univ _,by have := hl r (Finset.mem_univ _);omega⟩
    simp at hs
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h1
  refine ⟨j,changed.mp (by rw [hj];simp),?_⟩
  intro k hk
  exact Finset.mem_singleton.mp (hj ▸ (changed.mpr hk))

theorem minimum_matching (hx : Conference X) (hy : Conference Y) (hd : X≠Y)
    (h : distance X Y≤Fintype.card T) : ∃ m, Matching X Y m := by
  have hu (i : T) : ∃ j, X i j≠Y i j ∧ ∀ k, X i k≠Y i k → k=j := unique_columns hx hy hd h i
  choose f hf hg using hu
  have hi (i : T) : f (f i)=i := (hg _ _ (changed_symm hx hy (hf _))).symm
  let m : Equiv.Perm T := ⟨f,f,hi,hi⟩
  refine ⟨m,hi,?_,?_⟩
  · intro i he
    apply hf i
    change f i=i at he
    rw [he,hx.diag,hy.diag]
  intro i j
  exact ⟨hg i j,by rintro rfl;exact hf i⟩

omit [DecidableEq T] in
theorem Matching.exact_distance (hm : Matching X Y m) : distance X Y=Fintype.card T := by
  have he (i : T) : changes X Y i={m i} := by
    ext j
    rw [changed,hm.edges,Finset.mem_singleton]
  simp [distance,he]

omit [Fintype T] [DecidableEq T] in
lemma Matching.common (hm : Matching X Y m) {i j : T} (h : j≠m i) : X i j=Y i j := by
  by_contra he
  exact h ((hm.edges i j).mp he)

end FHTransfer.Trades
#print axioms FHTransfer.Trades.unique_columns
#print axioms FHTransfer.Trades.minimum_matching
#print axioms FHTransfer.Trades.Matching.exact_distance
#print axioms FHTransfer.Trades.Matching.common
