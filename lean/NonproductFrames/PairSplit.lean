import PairLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.PairForm
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition

variable {T : Type} [DecidableEq T] {X : Site T → Site T → ℂ}

lemma vertical_split (hx : Phase X) (hv : Vertical X) (hh : Coherent X) :
    ∃ A C, Phase A ∧ Phase C ∧ X=paired A C := by
  let A (i j : T) := X (i,false) (j,false)
  let C (i j : T) : ℂ := if i=j then 0 else X (i,false) (j,true)
  have ha : Phase A := ⟨fun _ => hx.diag _,fun i j h => hx.unit _ _ (by simp [h]),
    fun _ _ => hx.herm _ _⟩
  have hc : Phase C := by
    refine ⟨fun i => by simp [C],?_,?_⟩
    · intro i j h
      simp [C,h,hx.unit (i,false) (j,true) (by simp)]
    intro i j
    by_cases h : i=j
    · simp [C,h]
    simp only [C,if_neg h,if_neg (Ne.symm h),←(recover_pair hx hv hh h).1]
    exact hx.herm _ _
  refine ⟨A,C,ha,hc,?_⟩
  unfold Vertical at hv
  have hm (i : T) : X (i,true) (i,false)= -I := by
    rw [hx.herm (i,false),hv,Complex.conj_I]
  funext x y
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases h : i=j
  · subst j
    cases a <;> cases b <;> simp [paired,hv,hm,hx.diag]
  obtain ⟨e,g⟩ := recover_pair hx hv hh h
  cases a <;> cases b <;> simp [paired,A,C,h,e,g]

/-- Local recognition of an arbitrary commuting-pair candidate.
Commutation follows separately from the conference equation. -/
theorem coherent_iff (hx : Phase X) :
    Coherent X ↔ ∃ A C, Phase A ∧ Phase C ∧ Switch X (paired A C) := by
  constructor
  · intro hh
    obtain ⟨Y,hy,hv,hg⟩ := normalize_vertical hx
    obtain ⟨A,C,ha,hc,rfl⟩ := vertical_split hy hv (hh.pass hg)
    exact ⟨A,C,ha,hc,hg⟩
  rintro ⟨A,C,ha,hc,hg⟩
  exact (paired_coherent ha hc).pass hg.symm

end FHTransfer.PairForm
#print axioms FHTransfer.PairForm.vertical_split
#print axioms FHTransfer.PairForm.coherent_iff
