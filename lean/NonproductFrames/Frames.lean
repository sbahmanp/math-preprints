import Factor

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000

def ip {A : Type} [Fintype A] (x y : A → ℂ) := ∑ i,conj (x i)*y i

variable {G : Type} [AddCommGroup G] [Fintype G]

def synth (u v : G → ℂ) : G ⊕ G → G → ℂ
  | .inl s, i => u (i-s)
  | .inr t, i => v (i-t)

lemma ip_shift (f g : G → ℂ) (s t : G) :
    ip (fun i => f (i-s)) (fun i => g (i-t))=convolve (reflected f) g (s-t) := by
  apply Fintype.sum_equiv (Equiv.subRight t)
  intro i
  change _=conj (f (-(s-t-(i-t))))*g (i-t)
  rw [show -(s-t-(i-t))=i-s by abel]

lemma operator_shift (f : G → ℂ) (i j : G) :
    (∑ s,f (i-s)*conj (f (j-s)))=convolve (reflected f) f (i-j) := by
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro s
  change _=conj (f (-(i-j-(i-s))))*f (i-s)
  rw [show -(i-j-(i-s))=j-s by abel,mul_comm]

omit [AddCommGroup G] in
lemma ip_flip (x y : G → ℂ) : ‖ip x y‖=‖ip y x‖ := by
  have hx : ip x y=conj (ip y x) := by
    simp [ip,map_sum,mul_comm]
  rw [hx,RCLike.norm_conj]

variable [DecidableEq G]

/-- The columns are unit vectors. Their frame operator is twice
the identity and their off-diagonal inner products have the Welch modulus. -/
structure ETF (v : G ⊕ G → G → ℂ) : Prop where
  unit : ∀ s, ip (v s) (v s)=1
  tight : ∀ i j, (∑ s,v s i*conj (v s j)) = if i=j then 2 else 0
  equal : ∀ s t, s≠t → ‖ip (v s) (v t)‖ = 1/scale G

def Generated (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] :=
  ∃ u v : G → ℂ, ETF (synth u v)

lemma gram_etf {a c u v : G → ℂ} (hm : Gram a c u v) (h0 : a 0=0)
    (hu : ∀ x, x≠0 → ‖a x‖=1) (hc : ∀ x, ‖c x‖=1) : ETF (synth u v) := by
  have hnorm : ‖(scale G:ℂ)⁻¹‖=1/scale G := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos G),one_div]
  have hcross (s t : G) : ‖ip (synth u v (.inl s)) (synth u v (.inr t))‖=1/scale G := by
    change ‖ip (fun i => u (i-s)) (fun i => v (i-t))‖=_
    rw [ip_shift,hm.ab,Pi.smul_apply,smul_eq_mul,norm_mul,hc,hnorm,mul_one]
  constructor
  · rintro (s|s)
    · change ip (fun i => u (i-s)) (fun i => u (i-s))=_
      rw [ip_shift,hm.aa]
      simp [delta,h0]
    · change ip (fun i => v (i-s)) (fun i => v (i-s))=_
      rw [ip_shift,hm.bb]
      simp [delta,h0]
  · intro i j
    rw [Fintype.sum_sum_type]
    change (∑ s,u (i-s)*conj (u (j-s)))+(∑ s,v (i-s)*conj (v (j-s)))=_
    rw [operator_shift,operator_shift,hm.aa,hm.bb,Pi.add_apply,Pi.sub_apply]
    by_cases h : i=j <;> simp [delta,sub_eq_zero,h]
    ring
  · rintro (s|s) (t|t) h
    · have hn : s-t≠0 := sub_ne_zero.mpr (fun e => h (congrArg Sum.inl e))
      change ‖ip (fun i => u (i-s)) (fun i => u (i-t))‖=_
      rw [ip_shift,hm.aa,Pi.add_apply,delta,if_neg hn,zero_add,
        Pi.smul_apply,smul_eq_mul,norm_mul,hu _ hn,hnorm,mul_one]
    · exact hcross _ _
    · rw [ip_flip]
      exact hcross _ _
    · have hn : s-t≠0 := sub_ne_zero.mpr (fun e => h (congrArg Sum.inr e))
      change ‖ip (fun i => v (i-s)) (fun i => v (i-t))‖=_
      rw [ip_shift,hm.bb,Pi.sub_apply,delta,if_neg hn,zero_sub,norm_neg,
        Pi.smul_apply,smul_eq_mul,norm_mul,hu _ hn,hnorm,mul_one]

theorem produce {a c : G → ℂ} (ha : reflected a=a) (h0 : a 0=0)
    (hu : ∀ x, x≠0 → ‖a x‖=1) (hc : ∀ x, ‖c x‖=1)
    (hs : selfSquare a+corr c=(2*(Fintype.card G:ℂ)-1) • delta G) : Generated G := by
  obtain ⟨u,v,hm⟩ := synthesize ha hs
  exact ⟨u,v,gram_etf hm h0 hu hc⟩

end FHTransfer
#print axioms FHTransfer.gram_etf
#print axioms FHTransfer.produce
#print axioms FHTransfer.ip_shift
#print axioms FHTransfer.operator_shift
#print axioms FHTransfer.ip_flip
