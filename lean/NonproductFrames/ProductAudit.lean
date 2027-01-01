import Closed

open Matrix FHTransfer.Obstruction
open scoped Matrix ComplexConjugate Kronecker
noncomputable section
namespace ProductAudit
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {T R C : Type} [Fintype R] [Fintype C] [DecidableEq R]

/-- Arbitrary simultaneous relabeling and switching of row and column indices. -/
def switched {U : Type} (e : T ≃ U) (a : T → ℂ) (Q : Matrix U U ℂ) : Matrix T T ℂ :=
  Matrix.of fun x z => a x * Q (e x) (e z) * conj (a z)

/-- Glazyrin, Theorem 1. Only the unit entries of S off the diagonal matter. -/
theorem no_kronecker {B : Matrix T T ℂ} (ht : NoTemplate B)
    (e : T ≃ R × C) (a : T → ℂ) (S : Matrix R R ℂ) (X Y : Matrix C C ℂ)
    (hr : 1<Fintype.card R) (hc : 1<Fintype.card C)
    (hs : ∀ i j, i≠j → ‖S i j‖=1) (ha : ∀ x, ‖a x‖=1) :
    B ≠ switched e a (S ⊗ₖ X + (1:Matrix R R ℂ) ⊗ₖ Y) := by
  intro h
  refine ht R C e hr hc ⟨S,X,a,hs,ha,?_⟩
  intro x z hx
  rw [h]
  change a x * (S (e x).1 (e z).1 * X (e x).2 (e z).2 +
    (1:Matrix R R ℂ) (e x).1 (e z).1 * Y (e x).2 (e z).2) * conj (a z) = _
  rw [Matrix.one_apply_ne hx,zero_mul,add_zero,mul_assoc (a x) (S _ _) (X _ _)]

def pairSites (U : Type) : U ⊕ U ≃ U × Bool where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun := fun i => if i.2 then .inr i.1 else .inl i.1
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_,_|_⟩ <;> rfl

def two : Bool → Bool → ℂ
  | true, true => -1
  | _, _ => 1

/-- Fallon-Iverson, Theorem 6, equation (4). No hypothesis on beta is required. -/
theorem no_doubling {B : Matrix T T ℂ} (ht : NoTemplate B)
    (e : T ≃ R ⊕ R) (a : T → ℂ) (S : Matrix R R ℂ) (β : ℂ)
    (hr : 1<Fintype.card R)
    (hs : ∀ i j, i≠j → ‖S i j‖=1) (ha : ∀ x, ‖a x‖=1) :
    B ≠ switched e a (fromBlocks S (S+β • (1:Matrix R R ℂ))
      (S+conj β • (1:Matrix R R ℂ)) (-S)) := by
  intro h
  refine ht R Bool (e.trans (pairSites R)) hr (by simp)
    ⟨S,two,a,hs,ha,?_⟩
  intro x z hx
  rw [h]
  simp only [switched,Matrix.of_apply,Equiv.trans_apply] at hx ⊢
  generalize e x = u, e z = v at hx ⊢
  cases u <;> cases v <;>
    simp [pairSites] at hx <;>
    simp [pairSites,two,Matrix.one_apply_ne hx]

/-- The rank restriction of Fallon-Iverson at n=497 is incompatible with
    the equal nonidentity quotient counts of a one-orbit abelian harmonic input. -/
theorem harmonic_arithmetic (r : ℤ) (hr : (497-2*r)^2*496≤r*(497-r)) :
    ¬(496:ℤ) ∣ r*(r-1) := by
  have hmin : 243 ≤ r := by
    by_contra! h
    have h' : 0≤242-r := by omega
    nlinarith [sq_nonneg (242-r)]
  have hmax : r ≤ 254 := by
    by_contra! h
    have h' : 0≤r-255 := by omega
    nlinarith [sq_nonneg (r-255)]
  intro hd
  have h16 : (16:ℤ) ∣ r*(r-1) := dvd_trans (by norm_num) hd
  obtain ⟨a,ha⟩ := h16
  have h : r=243 ∨ r=244 ∨ r=245 ∨ r=246 ∨ r=247 ∨ r=248 ∨ r=249 ∨ r=250 ∨
      r=251 ∨ r=252 ∨ r=253 ∨ r=254 := by omega
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at ha <;> omega

end ProductAudit
#print axioms ProductAudit.no_kronecker
#print axioms ProductAudit.no_doubling
#print axioms ProductAudit.harmonic_arithmetic
