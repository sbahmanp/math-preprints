import Family
import Mathlib.NumberTheory.LSeries.PrimesInAP

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family.Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 4700000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

/-- If -1 is a nonsquare modulo p, a sum of two squares divisible by p is divisible by p². -/
lemma square_divisor {p a b : ℕ} [NeZero p]
    (h : ∀ x y : ZMod p, x^2+y^2=0 → x=0 ∧ y=0)
    (hd : p∣a^2+b^2) : p^2∣a^2+b^2 := by
  have hz : ((a^2+b^2:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  obtain ⟨ha,hb⟩ := h _ _ hz
  exact dvd_add (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp ha) _)
    (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hb) _)

def twoSquares (n : ℕ) := ∃ a b : ℕ, n=a^2+b^2

lemma three {n : ℕ} (hn : n%9=3) (hl : 3<n) :
    ¬twoSquares n ∧ ¬Nat.Prime n ∧ ∀ x k : ℕ, 2≤k → x^k≠n := by
  have hd : 3∣n := by omega
  have hh : ¬ 3^2∣n := by norm_num; omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,rfl⟩
    exact hh (square_divisor (p:=3) (by decide) hd)
  · intro hp
    rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega
  · intro x k hk e
    rw [←e] at hd hh
    exact hh (dvd_trans (pow_dvd_pow_of_dvd (Nat.prime_three.dvd_of_dvd_pow hd) 2)
      (pow_dvd_pow x hk))

lemma no_squares {p : ℕ} (hp : Nat.Prime p) (hr : p%4=3) {m : ℕ} (hm : 0<m)
    (hl : m<p) : ¬twoSquares (m*p) ∧ ∀ x k : ℕ, 2≤k → x^k≠m*p := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hd : p∣m*p := dvd_mul_left _ _
  have hs : ¬p^2∣m*p := by
    rw [sq,Nat.mul_dvd_mul_iff_right hp.pos]
    exact Nat.not_dvd_of_pos_of_lt hm hl
  constructor
  · rintro ⟨a,b,he⟩
    rw [he] at hd hs
    apply hs
    apply square_divisor _ hd
    intro x y h
    by_cases hy : y=0
    · rw [hy] at h; exact ⟨sq_eq_zero_iff.mp (by simpa using h),hy⟩
    have hq : IsSquare (-1:ZMod p) := by
      refine ⟨x/y,?_⟩
      rw [←sq,div_pow]
      field_simp
      linear_combination -h
    exact ((FiniteField.isSquare_neg_one_iff.mp hq) (by rwa [ZMod.card])).elim
  intro x k hk he
  rw [←he] at hd hs
  exact hs (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 2) (pow_dvd_pow x hk))


/-- The Fallon–Iverson parameter bound and a one-orbit abelian harmonic
quotient count are incompatible in every order 1 modulo 4 greater than one. -/
theorem harmonic_exclusion {d r : ℤ} (hd : 1<d) (hm : d%4=1)
    (hc : (d-2*r)^2*(d-1)≤r*(d-r)) : ¬(d-1)∣r*(r-1) := by
  have h : (d-2*r)^2<d := by
    by_contra! h
    have ha := mul_le_mul_of_nonneg_right h (show (0:ℤ)≤d-1 by omega)
    nlinarith only [ha,hc,sq_nonneg (d-2*r),mul_pos (show (0:ℤ)<d by omega) (show (0:ℤ)<3*d-4 by omega)]
  have hn : 1≤(d-2*r)^2 := by
    rcases lt_or_gt_of_ne (show d-2*r≠0 by omega) with e|e
    · nlinarith only [show d-2*r≤ -1 by omega]
    nlinarith only [show 1≤d-2*r by omega]
  rintro ⟨w,hw⟩
  have e : (d-2*r)^2-1=(d-1)*(d+1-4*r+4*w) := by
    linear_combination 4*hw
  have hp : 0≤d+1-4*r+4*w := by
    by_contra! hv
    have hl := mul_neg_of_pos_of_neg (sub_pos.mpr hd) hv
    linarith
  have hs : 1≤d+1-4*r+4*w := by omega
  nlinarith only [e,h,mul_le_mul_of_nonneg_left hs (sub_pos.mpr hd).le]

lemma unit72 {m : ℕ} (pm : m.Prime) (hm : 7≤m) : m.Coprime 72 := by
  apply pm.coprime_iff_not_dvd.mpr
  intro h
  have hv : m∣2^3*3^2 := by simpa using h
  rcases pm.dvd_mul.mp hv with h|h
  · have := Nat.le_of_dvd (by decide : 0<2) (pm.dvd_of_dvd_pow h)
    omega
  have := Nat.le_of_dvd (by decide : 0<3) (pm.dvd_of_dvd_pow h)
  omega

def partner (m : ℕ) := (29*(m%72)^5)%72

lemma partner_properties {m : ℕ} (pm : m.Prime) (hm : 7≤m) (hs : m%4=3) :
    (partner m).Coprime 72 ∧ partner m%4=3 ∧ (m*partner m)%72=29 := by
  have hall : ∀ x : Fin 72, x.val.Coprime 72 → x.val%4=3 →
      (partner x.val).Coprime 72 ∧ partner x.val%4=3 ∧ (x.val*partner x.val)%72=29 := by
    decide +kernel
  have hc : (m%72).Coprime 72 := by
    change Nat.gcd (m%72) 72=1
    rw [←Nat.gcd_rec,Nat.gcd_comm]
    exact unit72 pm hm
  have ha := hall ⟨m%72,Nat.mod_lt _ (by decide)⟩ hc (by dsimp;omega)
  have hx : partner (m%72)=partner m := by simp [partner]
  dsimp only at ha
  rw [hx] at ha
  refine ⟨ha.1,ha.2.1,?_⟩
  rw [Nat.mul_mod]
  simpa only [Nat.mul_mod (m%72),Nat.mod_mod] using ha.2.2

end FHTransfer.Family.Arithmetic
#print axioms FHTransfer.Family.Arithmetic.square_divisor
#print axioms FHTransfer.Family.Arithmetic.three
#print axioms FHTransfer.Family.Arithmetic.no_squares
#print axioms FHTransfer.Family.Arithmetic.harmonic_exclusion
#print axioms FHTransfer.Family.Arithmetic.unit72
#print axioms FHTransfer.Family.Arithmetic.partner_properties
