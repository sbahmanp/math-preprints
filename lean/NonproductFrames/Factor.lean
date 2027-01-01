import Transform

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000

lemma factor_symbol {a c : ℂ} (ha : conj a=a) (h : a*a+c*conj c=1) :
    ∃ x y : ℂ, conj x*x=1+a ∧ conj y*y=1-a ∧ conj x*y=c := by
  obtain ⟨r,hr⟩ : ∃ r : ℝ,(r:ℂ)=a := ⟨a.re,Complex.conj_eq_iff_re.mp ha⟩
  subst a
  have he : r*r+‖c‖^2=1 := by
    rw [Complex.mul_conj'] at h
    exact_mod_cast h
  have h₀ : 0≤1+r := by nlinarith [sq_nonneg ‖c‖]
  by_cases hz : 1+r=0
  · have hr : r= -1 := by linarith
    have hc : c=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c])
    refine ⟨0,Real.sqrt 2,?_,?_,?_⟩
    · simp [hr]
    · rw [Complex.conj_ofReal,←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (by norm_num)]
      simp [hr]
      ring
    · simp [hc]
  let x := Real.sqrt (1+r)
  have hx : (x:ℂ)*(x:ℂ)=1+(r:ℂ) := by
    rw [←Complex.ofReal_mul,←pow_two,Real.sq_sqrt h₀,Complex.ofReal_add,Complex.ofReal_one]
  have hp : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lt_of_le_of_ne h₀ (Ne.symm hz))).ne'
  refine ⟨x,c/x,?_,?_,?_⟩
  · rw [Complex.conj_ofReal,hx]
  · rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,hx]
    apply (div_eq_iff (by rw [←hx]; exact mul_ne_zero hp hp)).mpr
    linear_combination h
  · rw [Complex.conj_ofReal,mul_div_cancel₀ _ hp]

variable {G : Type} [AddCommGroup G] [Fintype G]
variable [DecidableEq G]

def scale (G : Type) [Fintype G] : ℝ := Real.sqrt (2*(Fintype.card G:ℝ)-1)

lemma scale_pos (G : Type) [Fintype G] [Nonempty G] : 0<scale G := by
  have hh : (1:ℝ)≤Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact Real.sqrt_pos.mpr (by linarith)

omit [DecidableEq G] in
lemma scale_sq : (scale G:ℂ)^2=2*(Fintype.card G:ℂ)-1 := by
  have hh : (1:ℝ)≤Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [←Complex.ofReal_pow,scale,Real.sq_sqrt (by linarith)]
  push_cast
  rfl

structure Gram (a c u v : G → ℂ) : Prop where
  aa : convolve (reflected u) u=delta G + (scale G:ℂ)⁻¹ • a
  bb : convolve (reflected v) v=delta G - (scale G:ℂ)⁻¹ • a
  ab : convolve (reflected u) v=(scale G:ℂ)⁻¹ • c

lemma synthesize {a c : G → ℂ} (ha : reflected a=a)
    (hs : selfSquare a+corr c=(2*(Fintype.card G:ℂ)-1) • delta G) :
    ∃ u v, Gram a c u v := by
  have h0 : (scale G:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos G).ne'
  have key (ψ : Freq G) :
      ∃ x y : ℂ, conj x*x=1+(scale G:ℂ)⁻¹*ft a ψ ∧
        conj y*y=1-(scale G:ℂ)⁻¹*ft a ψ ∧ conj x*y=(scale G:ℂ)⁻¹*ft c ψ := by
    apply factor_symbol
    · rw [map_mul,map_inv₀,Complex.conj_ofReal,←ft_reflect,ha]
    have h := congrArg (fun f => ft f ψ) hs
    change ft _ ψ=ft _ ψ at h
    rw [ft_add,selfSquare,corr,ft_prod,ft_prod,ft_reflect,ft_scale,ft_delta,mul_one,
      ←scale_sq] at h
    rw [map_mul,map_inv₀,Complex.conj_ofReal]
    field_simp
    linear_combination h
  choose f g hf hg hh using key
  refine ⟨ift f,ift g,?_,?_,?_⟩
  · apply ft_injective
    funext ψ
    rw [ft_prod,ft_reflect,ft_ift,ft_add,ft_scale,ft_delta,hf]
  · apply ft_injective
    funext ψ
    rw [ft_prod,ft_reflect,ft_ift,ft_sub,ft_scale,ft_delta,hg]
  · apply ft_injective
    funext ψ
    rw [ft_prod,ft_reflect,ft_ift,ft_ift,ft_scale,hh]

end FHTransfer
#print axioms FHTransfer.factor_symbol
#print axioms FHTransfer.synthesize
#print axioms FHTransfer.scale_pos
#print axioms FHTransfer.scale_sq
