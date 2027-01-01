import FlatPair

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew
open FHTransfer.Obstruction FHTransfer.Validation.Example

variable {T : Type} [DecidableEq T]

/-- A two-colour block signature with real matching entries. -/
def graphDouble (c : T → T → Bool) (ε : ℝ) (β : ℂ) (x y : Site T) : ℂ :=
  if x.1=y.1 then if x.2=y.2 then 0 else ε
  else
    let a : ℂ := if c x.1 y.1 then 1 else -1
    let d := if c x.1 y.1 then β else conj β
    if x.2=y.2 then if x.2 then -a else a
    else if x.2 then conj d else d

lemma graph_value (c : T → T → Bool) (ε : ℝ) (β : ℂ)
    {i j : T} (h : i≠j) (b : Bool) :
    tri (graphDouble c ε β) (i,false) (i,true) (j,b)=
      (if b then (-1:ℂ) else 1)*(if c i j then β else -conj β)*ε := by
  cases b <;> cases he : c i j <;> simp [tri,Obstruction.ratio,graphDouble,h,he]

def TwoEach [Fintype T] (c : T → T → Bool) (i : T) :=
  ∀ b : Bool, 2≤((Finset.univ.erase i).filter (fun j => c i j=b)).card

lemma TwoEach.again [Fintype T] {c : T → T → Bool} {i j : T}
    (hc : TwoEach c i) : ∃ k, i≠k ∧ j≠k ∧ c i j=c i k := by
  let s := (Finset.univ.erase i).filter (fun k => c i k=c i j)
  by_contra! he
  have hsub : s⊆{j} := by
    intro k hk
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hk
    have hi := (Finset.mem_erase.mp a).1
    apply Finset.mem_singleton.mpr
    by_contra h
    exact he k hi.symm (Ne.symm h) b.symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h1
  have h2 : 2≤s.card := hc _
  omega

theorem graph_flat [Fintype T] {c : T → T → Bool} {i : T}
    (hc : TwoEach c i) (ε : ℝ) (β : ℂ) :
    FlatPair (graphDouble c ε β) (i,false) (i,true) := by
  refine ⟨by simp,?_,?_⟩
  · rintro ⟨j,b⟩ hx hy
    have h : i≠j := by rintro rfl;cases b <;> simp_all
    obtain ⟨k,h1,h2,he⟩ := hc.again (j:=j)
    refine ⟨(k,b),by simp [h1],by simp [h1],by simp [h2],?_⟩
    rw [graph_value c ε β h,graph_value c ε β h1,he]
  refine ⟨|β.re*ε|,?_⟩
  rintro ⟨j,b⟩ hx hy
  have h : i≠j := by rintro rfl;cases b <;> simp_all
  rw [graph_value c ε β h]
  cases b <;> cases he : c i j <;> simp

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point}

theorem reject_graph [Nontrivial F] [Nontrivial G] [Fintype T]
    (hk : alternating K.p) (hl : alternating L.p)
    (hs : Separated (palette p)) {c : T → T → Bool} {i : T}
    (hc : TwoEach c i) (ε : ℝ) (β : ℂ) :
    ¬Congruent (sheet (tile K L (gridA p))) (graphDouble c ε β) :=
  reject_flat hk hl hs (graph_flat hc ε β)

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.graph_value
#print axioms FHTransfer.Recognition.TwoEach.again
#print axioms FHTransfer.Recognition.graph_flat
#print axioms FHTransfer.Recognition.reject_graph
