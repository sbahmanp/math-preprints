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

variable {T R S : Type} [DecidableEq T] [Fintype R] [Fintype S]

/-- Letters 0, 1, 2 stand for a hollow matrix, the identity and the all-ones matrix. -/
def letter (a : Fin 3) (W : T → T → ℂ) (x w : T) : ℂ :=
  if a=0 then W x w else if a=1 then (if x=w then 1 else 0) else 1

def tensorWord (u : R → Fin 3) (W : R → T → T → ℂ) (x w : R → T) : ℂ :=
  ∏ r, letter (u r) (W r) (x r) (w r)

/-- Only the two adjacency rules at a single coordinate are used. -/
def Adjacent (k i j : R) (u : R → Fin 3) :=
  (u i=1 → u j=2) ∧ (u i=2 → u k=1)

def wordSum (s : S → ℂ) (u : S → R → Fin 3) (W : S → R → T → T → ℂ)
    (x w : R → T) : ℂ :=
  ∑ a, s a * tensorWord (u a) (W a) x w

lemma word_compare {k i j : R} {u : R → Fin 3} {W : R → T → T → ℂ}
    (hu : Adjacent k i j u) (hw : ∀ a, W i a a=0)
    {x y w : R → T} (he : ∀ r, r≠j → x r=y r)
    (hx : x i=w i) (hy : y i=w i) (hk : x k≠w k) (hk' : y k≠w k) :
    tensorWord u W x w=tensorWord u W y w := by
  unfold tensorWord
  by_cases ha : u i=0
  · have h1 : letter (u i) (W i) (x i) (w i)=0 := by simp [letter,ha,hx,hw]
    have h2 : letter (u i) (W i) (y i) (w i)=0 := by simp [letter,ha,hy,hw]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) h1).trans
      (Finset.prod_eq_zero (Finset.mem_univ i) h2).symm
  by_cases hb : u i=1
  · apply Finset.prod_congr rfl
    intro r _
    by_cases h : r=j
    · subst r
      simp [letter,hu.1 hb]
    rw [he r h]
  have h : u k=1 := hu.2 (by omega)
  have h1 : letter (u k) (W k) (x k) (w k)=0 := by simp [letter,h,hk]
  have h2 : letter (u k) (W k) (y k) (w k)=0 := by simp [letter,h,hk']
  exact (Finset.prod_eq_zero (Finset.mem_univ k) h1).trans
    (Finset.prod_eq_zero (Finset.mem_univ k) h2).symm

lemma words_replicated [Fintype T] (hc : 3≤Fintype.card T)
    {k i j : R} (hi : i≠j) (hk : k≠i)
    (s : S → ℂ) {u : S → R → Fin 3} {W : S → R → T → T → ℂ}
    (hu : ∀ a, Adjacent k i j (u a)) (hw : ∀ a t, W a i t t=0) :
    Replicated (wordSum s u W) := by
  classical
  intro x
  obtain ⟨z,hz,_⟩ := third_choice hc (x j) (x j)
  let y : R → T := fun r => if r=j then z else x r
  choose v hv hv' using fun r => third_choice hc (x r) (y r)
  let w : R → T := fun r => if r=i then x r else v r
  have hkx : x k≠w k := by simpa [w,hk] using hv k
  have hky : y k≠w k := by simpa [w,hk] using hv' k
  have hxy : x≠y := fun a => hz (by simpa [y] using congrFun a j)
  refine ⟨y,w,hxy,fun a => hkx (congrFun a k),fun a => hky (congrFun a k),?_⟩
  unfold wordSum
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun t => s a*t) (word_compare (hu a) (hw a)
    (fun r hr => by simp [y,hr]) (by simp [w]) (by simp [w,y,hi]) hkx hky)

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : G → ℂ}

theorem reject_words [Fintype T] (ha : Clear A) (hc : 3≤Fintype.card T)
    {k i j : R} (hi : i≠j) (hk : k≠i)
    (s : S → ℂ) {u : S → R → Fin 3} {W : S → R → T → T → ℂ}
    (hu : ∀ a, Adjacent k i j (u a)) (hw : ∀ a t, W a i t t=0) :
    ¬Congruent (sheet A) (bordered (wordSum s u W)) :=
  reject_border ha (words_replicated hc hi hk s hu hw)

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.word_compare
#print axioms FHTransfer.Recognition.words_replicated
#print axioms FHTransfer.Recognition.reject_words
