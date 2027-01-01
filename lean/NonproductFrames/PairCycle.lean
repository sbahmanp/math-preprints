import PairOrientation
import PairSplit

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.PairForm
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition

variable {T : Type} {A C : T → T → ℂ}

/-- Equality of triangle products determines all entries up to a vertex gauge. -/
lemma switch_of_triangles [Nonempty T] (ha : Phase A) (hc : Phase C)
    (h : ∀ i j k, i≠j → i≠k → j≠k → tri A i j k=tri C i j k) :
    Switch A C := by
  classical
  obtain ⟨r⟩ := ‹Nonempty T›
  let a (i : T) : ℂ := if i=r then 1 else A i r*conj (C i r)
  have hn (i : T) : ‖a i‖=1 := by
    by_cases hi : i=r
    · simp [a,hi]
    simp [a,hi,ha.unit _ _ hi,hc.unit _ _ hi]
  refine ⟨a,hn,?_⟩
  intro i j
  simp only [Equiv.refl_apply]
  by_cases hij : i=j
  · subst j;simp [ha.diag,hc.diag]
  have at_r (k : T) (hk : k≠r) : A k r=a k*C k r := by
    simp only [a,if_neg hk]
    rw [mul_assoc,mul_comm (conj _),unit_cancel (hc.unit k r hk),mul_one]
  by_cases hr : j=r
  · subst j
    rw [show a r=1 by simp [a],map_one,mul_one]
    exact at_r _ hij
  by_cases hi : i=r
  · subst i
    rw [ha.herm j,at_r j hr,hc.herm j,show a r=1 by simp [a],map_mul,one_mul,mul_comm]
  symm
  calc
    _ = A i r*conj (A j r)*conj (tri C i j r) := by
      simp only [a,if_neg hi,if_neg hr,tri,Obstruction.ratio,map_mul,starRingEnd_self_apply]
      ring
    _ = (A i r*conj (A i r))*(A j r*conj (A j r))*A i j := by
      rw [←h i j r hij hi hr]
      simp only [tri,Obstruction.ratio,map_mul,starRingEnd_self_apply]
      ring
    _ = _ := by rw [unit_cancel (ha.unit _ _ hi),unit_cancel (ha.unit _ _ hr),one_mul,one_mul]

variable [DecidableEq T]

lemma paired_change (A C : T → T → ℂ) {a : T → ℂ} (ha : ∀ i, ‖a i‖=1) :
    Switch (paired (changeGauge a A) (changeGauge a C)) (paired A C) := by
  refine ⟨fun x => a x.1,fun _ => ha _,?_⟩
  rintro ⟨i,s⟩ ⟨j,t⟩
  by_cases h : i=j
  · subst j
    have hm : a i*I*conj (a i)=I := by rw [mul_comm (a i) I,mul_assoc,unit_cancel (ha i),mul_one]
    cases s <;> cases t <;> simp [paired,hm]
  cases s <;> cases t <;> simp [changeGauge,paired,h]

lemma couple_by_square_roots (ha : Phase A) (h : Switch A (mirror C)) :
    ∃ D, Phase D ∧ Switch (paired A C) (companion D) := by
  obtain ⟨a,hn,he⟩ := h
  choose v hv hv' using fun i => unit_half (hn i)
  let w (i : T) := conj (v i)
  have hw (i : T) : ‖w i‖=1 := by simp [w,hv]
  have hm : changeGauge w C=mirror (changeGauge w A) := by
    funext i j
    have hs := he i j
    simp only [Equiv.refl_apply,mirror,←hv' i,←hv' j,map_mul] at hs
    unfold mirror changeGauge
    rw [hs]
    simp only [w,map_mul,starRingEnd_self_apply]
    symm
    calc
      _ = (v i*conj (v i))*(v j*conj (v j))*(conj (v i)*C i j*v j) := by ring
      _ = _ := by rw [unit_cancel (hv i),unit_cancel (hv j),one_mul,one_mul]
  refine ⟨_,ha.change hw,?_⟩
  have g := paired_change A C hw
  rw [hm] at g
  exact g.symm

theorem paired_iff [Nonempty T] (ha : Phase A) (hc : Phase C) :
    Oriented (paired A C) ↔ Switch A (mirror C) := by
  constructor
  · intro h
    apply switch_of_triangles ha hc.mirrored
    intro i j k h1 h2 h3
    rw [oriented_product ha h h1 h2 h3]
    simp [tri,Obstruction.ratio,mirror]
  intro h
  obtain ⟨D,_,hg⟩ := couple_by_square_roots ha h
  exact (companion_oriented D).pass hg.symm

/-- With a prescribed matching, these two switching-invariant tests
are necessary and sufficient for exact companion form. -/
theorem companion_iff [Nonempty T] {X : Site T → Site T → ℂ} (hx : Phase X) :
    (Coherent X ∧ Oriented X) ↔ ∃ A, Phase A ∧ Switch X (companion A) := by
  constructor
  · rintro ⟨hl,ho⟩
    obtain ⟨A,C,ha,hc,hg⟩ := (coherent_iff hx).mp hl
    obtain ⟨D,hd,he⟩ := couple_by_square_roots ha ((paired_iff ha hc).mp (ho.pass hg))
    exact ⟨D,hd,hg.trans he⟩
  rintro ⟨A,ha,hg⟩
  exact ⟨(paired_coherent ha ha.mirrored).pass hg.symm,(companion_oriented A).pass hg.symm⟩

end FHTransfer.PairForm
#print axioms FHTransfer.PairForm.switch_of_triangles
#print axioms FHTransfer.PairForm.paired_change
#print axioms FHTransfer.PairForm.couple_by_square_roots
#print axioms FHTransfer.PairForm.paired_iff
#print axioms FHTransfer.PairForm.companion_iff
