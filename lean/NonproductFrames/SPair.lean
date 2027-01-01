import SDiv

open Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : G → ℂ} {e : Site G ≃ R × C}
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] {b : P × Q ≃+ G}


lemma arithmetic_even {p q r c : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : p≠q)
    (h : r*c=p*q*2) (hv : 2∣c) (hr : 1<r) :
    (p≤r ∧ ¬2*p∣c) ∨ (q≤r ∧ ¬2*q∣c) := by
  obtain ⟨k,hk⟩ := hv
  have he : r*k=p*q := Nat.eq_of_mul_eq_mul_right (by decide : 0<2)
    (by rw [hk] at h; rw [←h]; ring)
  have hu : r∣p*q := ⟨k,he.symm⟩
  have kill {a b : ℕ} (u : Nat.Prime a) (v : Nat.Prime b) (d : a≠b)
      (e : r*k=a*b) (w : a∣r) : a≤r ∧ ¬2*a∣c := by
    refine ⟨Nat.le_of_dvd (by omega) w,?_⟩
    intro ht
    rw [hk] at ht
    have hl := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp ht
    have hs : a*a∣a*b := e ▸ Nat.mul_dvd_mul w hl
    have hg := (Nat.mul_dvd_mul_iff_left u.pos).mp hs
    exact d ((Nat.dvd_prime v).mp hg |>.resolve_left u.ne_one)
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hu
  rcases (Nat.dvd_prime hp).mp ha with rfl|rfl
  · rcases (Nat.dvd_prime hq).mp hb with rfl|rfl
    · omega
    exact Or.inr (kill hq hp hd.symm (he.trans (mul_comm _ _)) ⟨1,by simpa using hab.symm⟩)
  exact Or.inl (kill hp hq hd he ⟨b,hab.symm⟩)

/-- When there are at least three blocks the inner order need not be even. -/
lemma arithmetic {p q r c : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hd : p≠q)
    (h : r*c=p*q*2) (hv : 2<r ∨ 2∣c) (hr : 1<r) :
    (p≤r ∧ ¬2*p∣c) ∨ (q≤r ∧ ¬2*q∣c) := by
  by_cases hc : 2∣c
  · exact arithmetic_even hp hq hd h hc hr
  have h2 : 2∣r := (Nat.prime_two.dvd_mul.mp (by rw [h]; exact dvd_mul_left 2 _)).resolve_right hc
  obtain ⟨k,hk⟩ := h2
  have he : k*(2*c)=p*q*2 := by rw [←h,hk]; ring
  have ht := hv.resolve_right hc
  rcases arithmetic_even hp hq hd he (dvd_mul_right _ _) (by omega) with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨by omega,fun d => b (dvd_trans d (dvd_mul_left _ _))⟩
  exact Or.inr ⟨by omega,fun d => b (dvd_trans d (dvd_mul_left _ _))⟩

def Primitive (B : Site G → Site G → ℂ) :=
  ∀ (R C : Type) [Fintype R] [Fintype C] (e : Site G ≃ R × C), ¬Block B e

theorem primitive [Fintype P] [Fintype Q] (ha : Clear A)
    (ta : Thin A b) (tb : Thin A (AddEquiv.prodComm.trans b))
    (hp : Nat.Prime (Fintype.card P)) (hq : Nat.Prime (Fintype.card Q))
    (hs : 4≤Fintype.card P) (ht : 4≤Fintype.card Q) (hd : Fintype.card P≠Fintype.card Q) :
    Primitive (sheet A) := by
  intro R C _ _ e h
  have hcard := Fintype.card_congr ((Equiv.prodCongr b.toEquiv (Equiv.refl Bool)).trans e)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_prod] at hcard
  rcases arithmetic hp hq hd hcard.symm h.shape h.outer with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2 (h.divisor ha (hs.trans h1) ta h1)
  exact h2 (h.divisor ha (ht.trans h1) tb h1)

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.arithmetic
#print axioms FHTransfer.Obstruction.primitive
#print axioms FHTransfer.Obstruction.arithmetic_even
