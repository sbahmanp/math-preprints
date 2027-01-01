import Arithmetic

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open Arithmetic

structure Exclusions (d : ℕ) : Prop where
  residue : d%72=29
  single : (2*d-1)%9=3
  nonsquare : ¬twoSquares d
  nondouble : ¬twoSquares (2*d-1)
  composite : ¬d.Prime
  twice : ¬(2*d-1).Prime
  no_power : ∀ x k : ℕ, 2≤k → x^k≠d
  no_seed : ∀ x k : ℕ, 2≤k → x^k≠2*d-1
  no_harmonic : ∀ r : ℤ, ((d:ℤ)-2*r)^2*(d-1)≤r*(d-r) → ¬((d:ℤ)-1)∣r*(r-1)

theorem exclusions {m n : ℕ} (pm : m.Prime) (pn : n.Prime) (hm : 7≤m)
    (hn : m<n) (am : m%4=3) (an : n%72=Arithmetic.partner m) : Exclusions (m*n) := by
  obtain ⟨_,hl,hp⟩ := Arithmetic.partner_properties pm hm am
  have hq : n%4=3 := by omega
  have hv : (m*n)%72=29 := by
    rw [Nat.mul_mod,an]
    rw [Nat.mul_mod] at hp
    simpa [Arithmetic.partner] using hp
  have hw : (2*(m*n)-1)%9=3 := by omega
  have hg : n<m*n := lt_mul_of_one_lt_left pn.pos (by omega)
  have h3 : 3<2*(m*n)-1 := by omega
  obtain ⟨a,b,c⟩ := three hw h3
  obtain ⟨d,e⟩ := no_squares pn hq pm.pos hn
  refine ⟨hv,hw,d,a,?_,b,e,c,?_⟩
  · intro h
    rcases (Nat.dvd_prime h).mp (dvd_mul_left n m) with h|h <;> omega
  intro r hr
  exact harmonic_exclusion (d:=((m*n:ℕ):ℤ)) (by omega) (by omega) hr

/-- Every large prime in one explicit reduced residue class gives the stated
matrix with the additional arithmetic exclusions. -/
theorem progression_family :
    ∃ N : ℕ, ∀ m n : ℕ, ∀ (pm : m.Prime) (pn : n.Prime),
      7≤m → m<n → N<n → m%4=3 → n%72=Arithmetic.partner m →
      DirectPair m n pm pn ∧ Exclusions (m*n) := by
  obtain ⟨N,h⟩ := direct_family
  refine ⟨N,?_⟩
  intro m n pm pn hm hn ht am an
  have hp := (Arithmetic.partner_properties pm hm am).2.1
  exact ⟨h m n pm pn (by omega) hn ht am (by omega),exclusions pm pn hm hn am an⟩

/-- In particular m can be fixed in advance. -/
theorem infinitely_many_right {m : ℕ} (pm : m.Prime) (hm : 7≤m) (am : m%4=3) (B : ℕ) :
    ∃ n : ℕ, ∃ pn : n.Prime, m<n ∧ B<n ∧ n%72=Arithmetic.partner m ∧ n%4=3 ∧
      DirectPair m n pm pn ∧ Exclusions (m*n) := by
  obtain ⟨N,h⟩ := progression_family
  obtain ⟨hc,hp,_⟩ := Arithmetic.partner_properties pm hm am
  obtain ⟨n,hn,pn,ha⟩ := Nat.forall_exists_prime_gt_and_modEq (max m (max N B))
    (q:=72) (a:=Arithmetic.partner m) (by decide) hc
  change n%72=Arithmetic.partner m%72 at ha
  have ha' : n%72=Arithmetic.partner m := by simpa [Arithmetic.partner] using ha
  exact ⟨n,pn,by omega,by omega,ha',by omega,h m n pm pn hm (by omega) (by omega) am ha'⟩

/-- Both prime factors may be taken arbitrarily large. -/
theorem cofinal (B : ℕ) :
    ∃ m n : ℕ, ∃ (pm : m.Prime) (pn : n.Prime),
      B<m ∧ 7≤m ∧ m<n ∧ m%4=3 ∧ n%4=3 ∧ DirectPair m n pm pn ∧ Exclusions (m*n) := by
  obtain ⟨m,h,pm,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 6)
    (q:=4) (a:=3) (by decide) (by decide)
  change m%4=3%4 at hm
  obtain ⟨n,pn,hn,_,_,hq,hf,he⟩ :=
    infinitely_many_right pm (by omega) (by omega) B
  exact ⟨m,n,pm,pn,by omega,by omega,hn,by omega,hq,hf,he⟩

theorem fixed_seven (B : ℕ) :
    ∃ n : ℕ, ∃ pn : n.Prime, 7<n ∧ B<n ∧ n%72=35 ∧
      DirectPair 7 n (by decide) pn ∧ Exclusions (7*n) := by
  obtain ⟨n,pn,h1,h2,h3,_,hf,he⟩ :=
    infinitely_many_right (m:=7) (by decide) le_rfl (by decide) B
  exact ⟨n,pn,h1,h2,h3,hf,he⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.exclusions
#print axioms FHTransfer.Family.progression_family
#print axioms FHTransfer.Family.infinitely_many_right
#print axioms FHTransfer.Family.cofinal
#print axioms FHTransfer.Family.fixed_seven
