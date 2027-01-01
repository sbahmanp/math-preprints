import Closed

open Matrix Complex FHTransfer FHTransfer.Obstruction
open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace Direct
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev Band := Fin 3

def r (m : ℝ) (i : Band) : ℝ := if i=0 then m-1 else -1
def k (m : ℝ) (i : Band) : ℝ :=
  if i=0 then 0 else if i=1 then Real.sqrt m else -Real.sqrt m

def label (K : Kernel G) (ψ : Freq G) (i : Band) : Prop :=
  ft (rest G) ψ = (r (Fintype.card G) i:ℂ) ∧ ft K.p ψ = (k (Fintype.card G) i:ℂ)

theorem has_label (K : Kernel G) (ψ : Freq G) : ∃ i, label K ψ i := by
  classical
  have h1 : ft (1:G → ℂ) ψ = if ψ=0 then (Fintype.card G:ℂ) else 0 := by
    simp [ft,AddChar.sum_eq_ite]
  have h2 := congrArg (fun a => ft a ψ) K.square
  change ft _ ψ=ft _ ψ at h2
  rw [ft_prod,ft_sub,ft_scale,ft_delta,mul_one,h1] at h2
  have hj : ft (rest G) ψ=(if ψ=0 then (Fintype.card G:ℂ) else 0)-1 := by
    rw [rest,ft_sub,h1,ft_delta]
  by_cases he : ψ=0
  · simp only [if_pos he,sub_self,mul_self_eq_zero] at h2 hj
    exact ⟨0,by simpa [r] using hj,by simpa [k] using h2⟩
  simp only [if_neg he,sub_zero] at h2 hj
  have hsq : (ft K.p ψ)^2 = (Real.sqrt (Fintype.card G):ℂ)^2 := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),sq,h2]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp|hp
  · exact ⟨1,by simpa [r] using hj,by simpa [k] using hp⟩
  · exact ⟨2,by simpa [r] using hj,by simpa [k] using hp⟩

/-- Kernels of the three orthogonal projections. -/
def proj (K : Kernel G) (i : Band) : G → ℂ :=
  let d : ℂ := Fintype.card G
  let z := d⁻¹ • (1:G → ℂ)
  if i=0 then z else (2:ℂ)⁻¹ • (delta G - z + ((k (Fintype.card G) i:ℂ)/d) • K.p)

theorem select (K : Kernel G) (ψ : Freq G) (i j : Band) (h : label K ψ i) :
    ft (proj K j) ψ = if j=i then 1 else 0 := by
  obtain ⟨hr,hk⟩ := h
  rw [rest,ft_sub,ft_delta] at hr
  have h1 := sub_eq_iff_eq_add.mp hr
  have hd : (Fintype.card G:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (Real.sqrt (Fintype.card G):ℂ)^2=(Fintype.card G:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    simp
  unfold proj
  dsimp only
  split <;> simp only [ft_scale,ft_add,ft_sub,ft_delta,h1,hk]
  all_goals fin_cases i <;> fin_cases j <;> first | contradiction |
    (norm_num [r,k] at * <;> field_simp <;> ring_nf <;> rw [hs] <;> ring)


def left (ψ : Freq (F × G)) := ψ.compAddMonoidHom (AddMonoidHom.inl F G)
def right (ψ : Freq (F × G)) := ψ.compAddMonoidHom (AddMonoidHom.inr F G)

omit [DecidableEq F] [DecidableEq G] in
lemma ft_tensor (a : F → ℂ) (b : G → ℂ) (ψ : Freq (F × G)) :
    ft (tensor a b) ψ=ft a (left ψ)*ft b (right ψ) := by
  have hh (x : F) (y : G) : ψ (x,y)=left ψ x * right ψ y := by
    change ψ (x,y)=ψ (x,0)*ψ (0,y)
    rw [←AddChar.map_add_eq_mul]
    simp
  simp only [ft,tensor,Fintype.sum_prod_type,hh,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)

omit [DecidableEq G] in
lemma ft_sum (f : Band → G → ℂ) (ψ : Freq G) :
    ft (∑ i,f i) ψ = ∑ i,ft (f i) ψ := by
  simp only [ft,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Only nine scalars occur in this inverse spectral transform. -/
def combine (K : Kernel F) (L : Kernel G) (z : Band → Band → ℂ) :=
  ∑ i,∑ j,z i j • tensor (proj K i) (proj L j)

theorem combine_ft {K : Kernel F} {L : Kernel G} (ψ : Freq (F × G))
    {i j : Band} (hi : label K (left ψ) i) (hj : label L (right ψ) j)
    (z : Band → Band → ℂ) : ft (combine K L z) ψ=z i j := by
  simp only [combine,ft_sum,ft_scale,ft_tensor,select K _ i _ hi,select L _ j _ hj]
  simp [mul_ite]

def eig (m n : ℝ) (p : Point) (i j : Band) : ℝ :=
  p 0*r m i+p 1*k m i + (p 2*r n j+p 3*k n j) +
   (p 4*r m i+p 5*k m i)*(p 6*r n j+p 7*k n j)

theorem tile_ft {K : Kernel F} {L : Kernel G} (ψ : Freq (F × G))
    {i j : Band} (hi : label K (left ψ) i) (hj : label L (right ψ) j)
    (p : Point) :
    ft (tile K L (gridA p)) ψ = (eig (Fintype.card F) (Fintype.card G) p i j:ℂ) := by
  simp only [tile,gridA,series,ft_add,ft_scale,ft_tensor,ft_delta,hi.1,hi.2,hj.1,hj.2,eig]
  push_cast
  ring

theorem joint_ft {K : Kernel F} {L : Kernel G} (ψ : Freq (F × G))
    {i j : Band} (hi : label K (left ψ) i) (hj : label L (right ψ) j)
    (p : Point) :
    ft (joint K L (gridB p) (gridD p)) ψ =
     (eig (Fintype.card F) (Fintype.card G) (mirror p) i j:ℂ)+I := by
  have hh : gridB p=gridA (mirror p) := by simp [gridB,gridA,mirror]
  rw [joint,hh,show gridD p=baseGrid 1 by rfl,tile_base,ft_add,ft_scale,ft_scale,ft_delta,
    tile_ft ψ hi hj]
  simp


/-- At each character the cross entry has imaginary part 1/rho, hence
    this positive square root cannot vanish. -/
theorem split_pair (a : ℝ) (b : ℂ) (hb : b≠0)
    (h : (a:ℂ)*(a:ℂ)+b*conj b=1) :
    let x : ℂ := Real.sqrt (1+a)
    let y := b/x
    0<1+a ∧ conj x*x=1+(a:ℂ) ∧ conj y*y=1-(a:ℂ) ∧ conj x*y=b := by
  have he : a*a+‖b‖^2=1 := by
    rw [Complex.mul_conj'] at h
    exact_mod_cast h
  have h₀ : 0<1+a := by
    have : 0 < ‖b‖^2 := pow_pos (norm_pos_iff.mpr hb) 2
    nlinarith [sq_nonneg (1+a)]
  let x := Real.sqrt (1+a)
  have hx : (x:ℂ)*(x:ℂ)=1+(a:ℂ) := by
    rw [←Complex.ofReal_mul,←pow_two,Real.sq_sqrt h₀.le,Complex.ofReal_add,Complex.ofReal_one]
  have hp : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h₀).ne'
  refine ⟨h₀,?_,?_,?_⟩
  · rw [Complex.conj_ofReal,hx]
  · rw [map_div₀,Complex.conj_ofReal,div_mul_div_comm,hx]
    apply (div_eq_iff (by rw [←hx]; exact mul_ne_zero hp hp)).mpr
    linear_combination h
  · rw [Complex.conj_ofReal,mul_div_cancel₀ _ hp]


def amp (m n ρ : ℝ) (p : Point) (i j : Band) : ℂ :=
  Real.sqrt (1+ρ⁻¹*eig m n p i j)

def cross (m n ρ : ℝ) (p : Point) (i j : Band) : ℂ :=
  (ρ:ℂ)⁻¹*((eig m n (mirror p) i j:ℂ)+I)/amp m n ρ p i j

def u (K : Kernel F) (L : Kernel G) (p : Point) :=
  combine K L (amp (Fintype.card F) (Fintype.card G) (FHTransfer.scale (F × G)) p)
def v (K : Kernel F) (L : Kernel G) (p : Point) :=
  combine K L (cross (Fintype.card F) (Fintype.card G) (FHTransfer.scale (F × G)) p)

theorem direct_gram (K : Kernel F) (L : Kernel G) {p : Point}
    (he : energy (Fintype.card F) (Fintype.card G) p =
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1)) :
    Gram (tile K L (gridA p)) (joint K L (gridB p) (gridD p)) (u K L p) (v K L p) := by
  let A := tile K L (gridA p)
  let C := joint K L (gridB p) (gridD p)
  let ρ := FHTransfer.scale (F × G)
  have h0 : (ρ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos _).ne'
  have key (ψ : Freq (F × G)) :
      conj (ft (u K L p) ψ)*ft (u K L p) ψ=1+(ρ:ℂ)⁻¹*ft A ψ ∧
      conj (ft (v K L p) ψ)*ft (v K L p) ψ=1-(ρ:ℂ)⁻¹*ft A ψ ∧
      conj (ft (u K L p) ψ)*ft (v K L p) ψ=(ρ:ℂ)⁻¹*ft C ψ := by
    obtain ⟨i,hi⟩ := has_label K (left ψ)
    obtain ⟨j,hj⟩ := has_label L (right ψ)
    let e := eig (Fintype.card F) (Fintype.card G) p i j
    have ha : ft A ψ=(e:ℂ) := tile_ft ψ hi hj p
    have hb : (ρ:ℂ)⁻¹*ft C ψ ≠ 0 := by
      apply mul_ne_zero (inv_ne_zero h0)
      change ft (joint K L _ _) ψ ≠ 0
      rw [joint_ft ψ hi hj]
      intro h
      have := congrArg Complex.im h
      simp at this
    have hh : ((ρ⁻¹*e:ℝ):ℂ)*((ρ⁻¹*e:ℝ):ℂ)+
        (ρ:ℂ)⁻¹*ft C ψ*conj ((ρ:ℂ)⁻¹*ft C ψ)=1 := by
      have h := congrArg (fun f => ft f ψ) (square_rule K L he)
      change ft (selfSquare A+corr C) ψ=ft _ ψ at h
      rw [ft_add,selfSquare,corr,ft_prod,ft_prod,ft_reflect,ft_scale,ft_delta,mul_one,
        ←scale_sq,ha] at h
      change (e:ℂ)*e+ft C ψ*conj (ft C ψ)=(ρ:ℂ)^2 at h
      rw [map_mul,map_inv₀,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_inv]
      field_simp
      linear_combination h
    have hx := (split_pair (ρ⁻¹*e) _ hb hh).2
    rw [Complex.ofReal_mul,Complex.ofReal_inv,←ha] at hx
    rw [u,v,combine_ft ψ hi hj,combine_ft ψ hi hj]
    dsimp [cross,amp] at *
    rw [show (eig _ _ (mirror p) i j:ℂ)+I=ft C ψ from (joint_ft ψ hi hj p).symm]
    exact hx
  constructor
  · apply ft_injective
    funext ψ
    rw [ft_prod,ft_reflect,ft_add,ft_scale,ft_delta]
    exact (key ψ).1
  · apply ft_injective
    funext ψ
    rw [ft_prod,ft_reflect,ft_sub,ft_scale,ft_delta]
    exact (key ψ).2.1
  · apply ft_injective
    funext ψ
    rw [ft_prod,ft_reflect,ft_scale]
    exact (key ψ).2.2


/-- No free Fourier phases have to be chosen in the four-balance theorem. -/
theorem direct_frame [Nontrivial F] [Nontrivial G] {K : Kernel F} {L : Kernel G}
    (hk : alternating K.p) (hl : alternating L.p) {p : Point} (hu : UnitPairs p) :
    (ETF (synth (u K L p) (v K L p)) ∧
      ExactGram (u K L p) (v K L p) (twoSheet (tile K L (gridA p)))) ↔
      balances (Fintype.card F) (Fintype.card G) p=0 := by
  constructor
  · intro h
    exact (four_balance_frame hk hl hu).mp ⟨_,_,h⟩
  intro h
  have hm := direct_gram K L (balances_suffice hu h)
  have hf := gram_etf hm (hollow K L p) (first_phase K L hk hl hu) (phase K L hk hl hu)
  rw [partner hk hl p] at hm
  exact ⟨hf,exact_gram (tile_star K L _) (hollow K L p) hm⟩

open FHTransfer.Validation.Example

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem explicit_994 :
    ∃ (θ : Fin 8 → ℝ) (K : Kernel Left) (L : Kernel Right),
      let p := point θ
      let f := u K L p ∘ crt
      let g := v K L p ∘ crt
      let B := pullGram crt (twoSheet (tile K L (gridA p)))
      ‖θ‖≤1 ∧ polynomial p=0 ∧
      (∀ w, ‖w‖≤1 → polynomial (point w)=0 → w=θ) ∧
      K.p=chi (F:=Left) I ∧ L.p=chi (F:=Right) I ∧
      ETF (synth f g) ∧ ExactGram f g B ∧ Conference B ∧ NoTemplate B ∧
      synthesis f g * (synthesis f g)ᴴ=(2:ℂ) • (1:Matrix Cycle Cycle ℂ) ∧
      (synthesis f g)ᴴ * synthesis f g=1+(Real.sqrt 993:ℂ)⁻¹ • B ∧
      B*B=(993:ℂ) • (1:Matrix (Site Cycle) (Site Cycle) ℂ) := by
  obtain ⟨θ,⟨ht,he⟩,hu⟩ := unique_in_box
  obtain ⟨K,eqk,hk⟩ := named_field (F:=Left) (by rw [ZMod.card])
  obtain ⟨L,eql,hl⟩ := named_field (F:=Right) (by rw [ZMod.card])
  have hb : balances (Fintype.card Left) (Fintype.card Right) (point θ)=0 := by
    simpa only [Left,Right,ZMod.card,Nat.cast_ofNat] using concrete_balances he
  have hh := (direct_frame hk hl (valid_pairs he)).mpr hb
  have hp := prime_palette hk hl (separated ht he)
    (by simp only [Left,ZMod.card]; decide)
    (by simp only [Right,ZMod.card]; decide)
    (by simp only [Left,ZMod.card]; decide)
    (by simp only [Right,ZMod.card]; decide)
    (by simp only [Left,Right,ZMod.card]; decide)
  obtain ⟨hf,hg,_⟩ := transport crt hh.1 hh.2 hp
  have hc := conference_of_gram hf hg
  refine ⟨θ,K,L,ht,he,fun w hw hw' => hu w ⟨hw,hw'⟩,eqk,eql,hf,hg,hc,
    exact_template_free hk hl ht he,operator hf,?_,?_⟩
  · rw [←counts.2.2.2]
    exact exact_matrix hg
  · have hx := hc.square
    rw [counts.2.1] at hx
    rw [show ((994:ℕ):ℂ)-1=993 by norm_num] at hx
    exact hx

end Direct
#print axioms Direct.has_label
#print axioms Direct.select
#print axioms Direct.ft_tensor
#print axioms Direct.ft_sum
#print axioms Direct.combine_ft
#print axioms Direct.tile_ft
#print axioms Direct.joint_ft
#print axioms Direct.split_pair
#print axioms Direct.direct_gram
#print axioms Direct.direct_frame
#print axioms Direct.explicit_994
