import JMul

open Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Validation
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n : ℕ}

lemma Bound.total {f : Vec n → ℝ} {j : Jet n} (hf : Bound f j)
    {x y : Vec n} (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    |f x-f y|≤((length j.l+j.e:ℤ):ℝ)*‖x-y‖ := by
  rw [Int.cast_add,add_mul]
  have h := hf.local' x y hx hy
  have a := apply_bound j.l (x-y)
  calc
    _ = |action j.l (x-y)+(f x-f y-action j.l (x-y))| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (add_le_add a h)

lemma fixed_half (f : Vec n → Vec n) (h0 : ‖f 0‖≤1/2)
    (h : ∀ x y : Vec n, ‖x‖≤1 → ‖y‖≤1 → ‖f x-f y‖≤1/2*‖x-y‖) :
    ∃ x, ‖x‖≤1 ∧ f x=x := by
  let U := Metric.closedBall (0 : Vec n) 1
  have mem (x : Vec n) : x ∈ U ↔ ‖x‖≤1 := by simp [U,Metric.mem_closedBall]
  have hz : (0 : Vec n) ∈ U := by simp [mem]
  have stable : Set.MapsTo f U U := by
    intro x hx
    rw [mem]
    have h1 := h x 0 ((mem x).mp hx) (by simp)
    rw [sub_zero] at h1
    linarith [norm_sub_norm_le (f x) (f 0), (mem x).mp hx]
  have hl : LipschitzOnWith ⟨1/2,by norm_num⟩ f U := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact h x y ((mem x).mp hx) ((mem y).mp hy)
  have hc : IsCompact U := isCompact_closedBall _ _
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ⟨0,hz⟩ (hl.continuousOn.sub continuousOn_id).norm
  refine ⟨x,(mem x).mp hx,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have hu : ‖f x-x‖≤‖f (f x)-f x‖ := hm (stable hx)
  linarith [h (f x) x ((mem _).mp (stable hx)) ((mem _).mp hx),norm_nonneg (f x-x)]

def residual (M : ℤ) (i : Fin n) (j : Jet n) := length (fun k => elementary M i k-j.l k)+j.e

def Valid (M : ℤ) (i : Fin n) (j : Jet n) :=
  2*|j.c|≤M ∧ 2*residual M i j≤M

instance (M : ℤ) (i : Fin n) (j : Jet n) : Decidable (Valid M i j) := by
  unfold Valid
  infer_instance

lemma validate {f : Vec n → Vec n} {J : Fin n → Jet n} {M : ℤ}
    (hM : 0<M) (h : ∀ i, Bound (fun x => f x i) (J i)) (v : ∀ i, Valid M i (J i)) :
    ∃ x, ‖x‖≤1 ∧ ∀ i, f x i=0 := by
  let g : Vec n → Vec n := fun x i => ((M:ℝ)*x i-f x i)/(M:ℝ)
  have hp : (0:ℝ)<M := by exact_mod_cast hM
  have h0 : ‖g 0‖≤1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/2)).mpr ?_
    intro i
    simp only [g,Pi.zero_apply,mul_zero,zero_sub,Real.norm_eq_abs,abs_div,abs_neg,
      (h i).origin,abs_of_pos hp,div_le_iff₀ hp]
    have hh : 2*|((J i).c:ℝ)|≤M := by exact_mod_cast (v i).1
    linarith
  have ht : ∀ x y : Vec n, ‖x‖≤1 → ‖y‖≤1 → ‖g x-g y‖≤1/2*‖x-y‖ := by
    intro x y hx hy
    refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤1/2*‖x-y‖)).mpr ?_
    intro i
    have hu := ((Bound.affine 0 (elementary M i)).sub (h i)).total hx hy
    have hi : |(M*x i-f x i)-(M*y i-f y i)|≤(residual M i (J i):ℝ)*‖x-y‖ := by
      simpa [apply_element,Jet.sub,Jet.affine,residual] using hu
    have hj : 2*(residual M i (J i):ℝ)≤M := by exact_mod_cast (v i).2
    simp only [g,Pi.sub_apply,Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hj (norm_nonneg (x-y))]
  obtain ⟨x,hx,e⟩ := fixed_half g h0 ht
  refine ⟨x,hx,fun i => ?_⟩
  have hi : ((M:ℝ)*x i-f x i)/(M:ℝ)=x i := congrFun e i
  rw [div_eq_iff hp.ne'] at hi
  linarith

end FHTransfer.Validation
#print axioms FHTransfer.Validation.fixed_half
#print axioms FHTransfer.Validation.validate
#print axioms FHTransfer.Validation.Bound.total
