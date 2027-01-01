import SGram

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {u v : G → ℂ} {B : Matrix (Site G) (Site G) ℂ}

structure Conference {T : Type} [Fintype T] [DecidableEq T] (B : Matrix T T ℂ) : Prop where
  diag : ∀ i, B i i=0
  herm : ∀ i j, conj (B i j)=B j i
  unit : ∀ i j, i≠j → ‖B i j‖=1
  square : B*B=((Fintype.card T:ℂ)-1) • (1:Matrix T T ℂ)

def enumeration (G : Type) : Site G ≃ G ⊕ G where
  toFun := wrap
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by rintro ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro (i|i) <;> rfl

def synthesis (u v : G → ℂ) : Matrix G (Site G) ℂ :=
  Matrix.of (fun i j => synth u v (wrap j) i)

theorem operator (h : ETF (synth u v)) :
    synthesis u v * (synthesis u v)ᴴ=(2:ℂ) • (1:Matrix G G ℂ) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply]
  trans ∑ s, synth u v s i * conj (synth u v s j)
  · exact Fintype.sum_equiv (enumeration G) _ _ (fun _ => rfl)
  rw [h.tight]
  split <;> simp

theorem exact_matrix (e : ExactGram u v B) :
    (synthesis u v)ᴴ * synthesis u v=1+(scale G:ℂ)⁻¹ • B := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  exact e i j

lemma square_from_gram (h : ETF (synth u v)) (e : ExactGram u v B) :
    B*B=((Fintype.card (Site G):ℂ)-1) • (1:Matrix (Site G) (Site G) ℂ) := by
  let Z := synthesis u v
  have h1 : (Zᴴ*Z)*(Zᴴ*Z)=(2:ℂ) • (Zᴴ*Z) := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Z Zᴴ Z,show Z*Zᴴ=_ from operator h,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have h2 : Zᴴ*Z=1+(scale G:ℂ)⁻¹ • B := exact_matrix e
  rw [h2,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul] at h1
  have h3 : ((scale G:ℂ)⁻¹*(scale G:ℂ)⁻¹) • (B*B)=(1:Matrix (Site G) (Site G) ℂ) := by
    rw [two_smul ℂ] at h1
    have t := add_left_cancel h1
    rw [add_comm] at t
    exact add_right_cancel t
  have hs : (scale G:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos G).ne'
  have hc : (Fintype.card (Site G):ℂ)-1=(scale G:ℂ)^2 := by
    rw [scale_sq]
    simp [Site,mul_comm]
  rw [hc,←h3,smul_smul,show (scale G:ℂ)^2*((scale G:ℂ)⁻¹*(scale G:ℂ)⁻¹)=1 by field_simp,
    one_smul]

theorem conference_of_gram (h : ETF (synth u v)) (e : ExactGram u v B) :
    Conference B := by
  have hs : (scale G:ℂ)⁻¹≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos G).ne')
  refine ⟨?_,?_,?_,square_from_gram h e⟩
  · intro i
    have he := e i i
    rw [h.unit,if_pos rfl] at he
    exact (mul_eq_zero.mp (add_left_cancel (he.symm.trans (add_zero _).symm))).resolve_left hs
  · intro i j
    have he : conj (ip (synth u v (wrap i)) (synth u v (wrap j)))=
        ip (synth u v (wrap j)) (synth u v (wrap i)) := by simp [ip,map_sum,mul_comm]
    rw [e,e,map_add,map_mul,map_inv₀,conj_ofReal] at he
    by_cases h0 : i=j
    · subst j
      simp only [if_true,map_one] at he
      exact mul_left_cancel₀ hs (add_left_cancel he)
    simp only [if_neg h0,if_neg (Ne.symm h0),map_zero,zero_add] at he
    exact mul_left_cancel₀ hs he
  intro i j hij
  have he := h.equal (wrap i) (wrap j) (fun r => hij ((enumeration G).injective r))
  rw [e,if_neg hij,zero_add,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos G),one_div] at he
  exact mul_left_cancel₀ (inv_ne_zero (scale_pos G).ne') (he.trans (mul_one _).symm)

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.operator
#print axioms FHTransfer.Obstruction.exact_matrix
#print axioms FHTransfer.Obstruction.square_from_gram
#print axioms FHTransfer.Obstruction.conference_of_gram
