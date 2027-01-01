import PairGauge

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.PairForm
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition

variable {T : Type}
variable {X Y : Site T → Site T → ℂ}

/-- The matched-pair triangle signature. -/
def linked (X : Site T → Site T → ℂ) (x y : Site T) : ℂ := tri X x (twin x) y

/-- Local conditions on the four sites over two distinct locations. -/
def Coherent (X : Site T → Site T → ℂ) :=
  ∀ x y : Site T, x.1≠y.1 →
    linked X y x= -conj (linked X x y) ∧
    linked X x (twin y)=conj (linked X x y)

lemma Coherent.pass (h : Coherent X) (g : Switch X Y) : Coherent Y := by
  intro x y hxy
  simp only [linked,←g.triangles]
  exact h x y hxy

variable [DecidableEq T] {A C : T → T → ℂ}

/-- Imaginary vertical entries, opposite diagonal blocks, equal
off-diagonal kernels at distinct locations. -/
def paired (A C : T → T → ℂ) (x y : Site T) : ℂ :=
  if x.1=y.1 then (if x.2=y.2 then 0 else if x.2 then -I else I)
  else if x.2=y.2 then (if x.2 then -A x.1 y.1 else A x.1 y.1)
  else C x.1 y.1

def companion (A : T → T → ℂ) := paired A (mirror A)

lemma paired_phase (ha : Phase A) (hc : Phase C) : Phase (paired A C) := by
  refine ⟨fun i => by simp [paired],?_,?_⟩
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> by_cases g : i=j
    all_goals try subst j; simp_all [paired]
    all_goals simp [paired,g,ha.unit _ _ g,hc.unit _ _ g]
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ <;> by_cases g : i=j
  all_goals try subst j; simp [paired]
  all_goals simp [paired,g,Ne.symm g,ha.herm i j,hc.herm i j]

omit [DecidableEq T] in
lemma Phase.mirrored (ha : Phase A) : Phase (mirror A) := by
  refine ⟨fun i => by simp [mirror,ha.diag],fun i j h => by simp [mirror,ha.unit _ _ h],?_⟩
  intro i j
  simp [mirror,ha.herm i j]

lemma paired_coherent (ha : Phase A) (hc : Phase C) : Coherent (paired A C) := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> simp only at h <;>
    simp [linked,tri,Obstruction.ratio,twin,paired,h,h.symm,ha.herm i j,hc.herm i j] <;> ring

omit [DecidableEq T] in
lemma recover_pair (hx : Phase X) (hv : Vertical X) (hh : Coherent X)
    {i j : T} (h : i≠j) :
    X (i,true) (j,false)=X (i,false) (j,true) ∧
    X (i,true) (j,true)= -X (i,false) (j,false) := by
  unfold Vertical at hv
  obtain ⟨h1,h2⟩ := hh (i,false) (j,false) h
  have a := hx.nz (show (i,false)≠(j,false) by simp [h])
  have b := hx.nz (show (i,false)≠(j,true) by simp)
  simp only [linked,tri,Obstruction.ratio,twin,Bool.not_false,hv,Complex.conj_I,map_mul,
    starRingEnd_self_apply,map_neg,neg_neg,
    hx.herm (i,false) (j,false),hx.herm (i,false) (j,true)] at h1 h2
  have he : X (i,true) (j,false)=X (i,false) (j,true) := by
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr a))
    linear_combination h1
  refine ⟨he,?_⟩
  rw [he] at h2
  apply (starRingEnd ℂ).injective
  rw [map_neg]
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero b)
  linear_combination -h2

end FHTransfer.PairForm
#print axioms FHTransfer.PairForm.Coherent.pass
#print axioms FHTransfer.PairForm.paired_phase
#print axioms FHTransfer.PairForm.Phase.mirrored
#print axioms FHTransfer.PairForm.paired_coherent
#print axioms FHTransfer.PairForm.recover_pair
