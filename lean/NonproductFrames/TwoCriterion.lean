import FullObstruction

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {T C : Type} {B : T → T → ℂ} {g : T ≃ Bool × C}

lemma phase_inverse {z : ℂ} (h : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',h]
  norm_num

lemma Template.of_phases (hu : ∀ x y, x≠y → ‖B x y‖=1)
    (hh : ∀ x y, conj (B x y)=B y x) (w : C → ℂ)
    (hw : ∀ i, ‖w i‖=1) (he : ∀ i j, crossPair B g i j=w i*w j) :
    Template B g := by
  let a (x : T) := if (g x).1 then (1:ℂ) else w (g x).2
  let H (i j : C) := crossEntry B g i j*conj (w i)
  have h1 (i j : C) : ‖crossEntry B g i j‖=1 := hu _ _ (by simp)
  have h2 (i j : C) : ‖H i j‖=1 := by simp [H,h1,hw]
  have hx (i j : C) : H i j*H j i=1 := by
    calc
      _ = crossPair B g i j*conj (w i)*conj (w j) := by unfold H crossPair; ring
      _ = w i*conj (w i)*(w j*conj (w j)) := by rw [he]; ring
      _ = _ := by rw [phase_inverse (hw i),phase_inverse (hw j),one_mul]
  have hy (i j : C) : conj (H i j)=H j i := by
    apply mul_left_cancel₀ (show H i j≠0 by intro ht; have := h2 i j; simp [ht] at this)
    rw [phase_inverse (h2 i j),hx]
  have hz (i j : C) : B (g.symm (false,i)) (g.symm (true,j))=w i*H i j := by
    change crossEntry B g i j=_
    unfold H
    rw [mul_left_comm,phase_inverse (hw i),mul_one]
  refine ⟨fun _ _ => 1,H,a,by simp,?_,?_⟩
  · intro x
    unfold a
    split <;> simp [hw]
  intro x y
  obtain ⟨⟨b,i⟩,rfl⟩ := g.symm.surjective x
  obtain ⟨⟨c,j⟩,rfl⟩ := g.symm.surjective y
  cases b <;> cases c <;> simp [a]
  · exact hz i j
  rw [←hh,hz,map_mul,hy,mul_comm]

/-- For any fixed enumeration into two equal parts, one pivot row of the symmetric
    entry-product matrix determines whether the two off-diagonal templates can coincide. -/
theorem two_part_criterion (hu : ∀ x y, x≠y → ‖B x y‖=1)
    (hh : ∀ x y, conj (B x y)=B y x) (p : C) :
    Template B g ↔ ∀ i j,
      crossPair B g i j*crossPair B g p p=crossPair B g i p*crossPair B g j p := by
  constructor
  · intro h i j
    obtain ⟨w,s,t⟩ := h.rank_one hu hh
    rw [t i j,t p p,t i p,t j p]
    ring
  intro hp
  have norm (i j : C) : ‖crossEntry B g i j‖=1 := hu _ _ (by simp)
  let z := crossEntry B g p p
  let w (i : C) := crossPair B g i p*conj z
  apply Template.of_phases hu hh w
  · intro i
    simp [w,z,crossPair,norm]
  intro i j
  have hz : z*conj z=1 := phase_inverse (norm p p)
  calc
    _ = crossPair B g i j*(z*conj z)*(z*conj z) := by rw [hz,mul_one,mul_one]
    _ = crossPair B g i j*crossPair B g p p*(conj z*conj z) := by
      change _=crossPair B g i j*(z*z)*(conj z*conj z)
      ring
    _ = _ := by rw [hp]; unfold w; ring

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.phase_inverse
#print axioms FHTransfer.Obstruction.Template.of_phases
#print axioms FHTransfer.Obstruction.two_part_criterion
