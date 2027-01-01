import Progression

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

/-- The family conclusion in elementary matrix notation with quantified
switching and arbitrary choices of both block sizes. -/
theorem matrices :
  ∃ N : ℕ, ∀ m n : ℕ, ∀ (pm : Nat.Prime m) (pn : Nat.Prime n),
    m<n → N<n → m%4=3 → n%4=3 →
    letI : NeZero (m*n) := ⟨Nat.mul_ne_zero pm.ne_zero pn.ne_zero⟩
    ∃ (u v : ZMod (m*n) → ℂ)
      (B : Matrix (ZMod (m*n) × Bool) (ZMod (m*n) × Bool) ℂ),
    let F : Matrix (ZMod (m*n)) (ZMod (m*n) × Bool) ℂ :=
      Matrix.of fun i j => if j.2 then v (i-j.1) else u (i-j.1)
    Fintype.card (ZMod (m*n))=(m*n) ∧ Fintype.card (ZMod (m*n) × Bool)=2*(m*n) ∧
    (∀ j, (Fᴴ*F) j j=1) ∧
    (∀ j k, j≠k → ‖(Fᴴ*F) j k‖=1/Real.sqrt (2*((m*n:ℕ):ℝ)-1)) ∧
    F*Fᴴ=(2:ℂ) • (1:Matrix (ZMod (m*n)) (ZMod (m*n)) ℂ) ∧
    Fᴴ*F=1+(Real.sqrt (2*((m*n:ℕ):ℝ)-1):ℂ)⁻¹ • B ∧
    Bᴴ=B ∧ (∀ j, B j j=0) ∧ (∀ j k, j≠k → ‖B j k‖=1) ∧
    B*B=((2:ℂ)*((m*n:ℕ):ℂ)-1) • (1:Matrix (ZMod (m*n) × Bool) (ZMod (m*n) × Bool) ℂ) ∧
    ∀ (R C : Type) [Fintype R] [Fintype C] (e : ZMod (m*n) × Bool ≃ R × C)
      (s : R → R → ℂ) (H : C → C → ℂ) (a : ZMod (m*n) × Bool → ℂ),
      1<Fintype.card R → 1<Fintype.card C →
      (∀ i j, i≠j → ‖s i j‖=1) → (∀ x, ‖a x‖=1) →
      ∃ x z, (e x).1≠(e z).1 ∧
        B x z≠a x*s (e x).1 (e z).1*H (e x).2 (e z).2*conj (a z) := by
  obtain ⟨N,h⟩ := direct_family
  refine ⟨N,?_⟩
  intro m n pm pn hn ht am an
  have hm : 3≤m := by omega
  letI : Fact (Nat.Prime m) := ⟨pm⟩
  letI : Fact (Nat.Prime n) := ⟨pn⟩
  obtain ⟨co,p,K,L,_,_,_,_,_,hf,_,hc,hnt,_,dim,card,hop,hgr,hs,_⟩ :=
    h m n pm pn hm hn ht am an
  let e := (ZMod.chineseRemainder co).toAddEquiv
  let u := Direct.u K L p ∘ e
  let v := Direct.v K L p ∘ e
  let B := FHTransfer.Obstruction.pullGram e
    (FHTransfer.Obstruction.twoSheet (tile K L (gridA p)))
  let F : Matrix (ZMod (m*n)) (ZMod (m*n) × Bool) ℂ :=
    Matrix.of fun i j => if j.2 then v (i-j.1) else u (i-j.1)
  have sy : F=FHTransfer.Obstruction.synthesis u v := by
    apply Matrix.ext;intro i j
    rcases j with ⟨_,_|_⟩ <;> rfl
  have gr : Fᴴ*F=1+(Real.sqrt (2*((m*n:ℕ):ℝ)-1):ℂ)⁻¹ • B := by
    rw [sy]; exact hgr
  refine ⟨u,v,B,dim,card,?_,?_,?_,gr,?_,hc.diag,hc.unit,hs,?_⟩
  · intro j
    change (Fᴴ*F) j j=1
    rw [gr]
    simp [show B j j=0 from hc.diag j]
  · intro j k h
    change ‖(Fᴴ*F) j k‖=_
    rw [gr,Matrix.add_apply,Matrix.one_apply_ne h,zero_add,Matrix.smul_apply,smul_eq_mul,
      norm_mul,hc.unit j k h,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),one_div]
  · change F*Fᴴ=_
    rw [sy]
    exact hop
  · apply Matrix.ext
    intro i j
    exact hc.herm j i
  intro R C _ _ e s H a hR hC h1 h2
  by_contra! h
  exact hnt R C e hR hC ⟨s,H,a,h1,h2,h⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.matrices
