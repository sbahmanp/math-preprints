import TradeGraph

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} {m : Equiv.Perm T}
variable {X Y : T → T → ℂ}

def relativePhase (X Y : T → T → ℂ) (i j : T) : ℂ := X i j*conj (Y i j)

def AgreeAway (X Y : T → T → ℂ) (m : Equiv.Perm T) :=
  ∀ i j k, Edge m i j → Edge m j k → Edge m i k → tri X i k j=tri Y i k j

lemma relative_gain (hx : Phase X) (hy : Phase Y) (h : AgreeAway X Y m) :
    Gain m (relativePhase X Y) := by
  constructor
  · intro i j he
    simp [relativePhase,hx.unit i j he.1,hy.unit i j he.1]
  · intro i j _
    simp [relativePhase,hx.herm i j,hy.herm i j]
  intro i j k a b c
  have h1 := h i j k a b c
  have ht := unit_cancel (hx.tri_unit c.1 a.1 b.1.symm)
  have hz : tri X i k j*conj (tri Y i k j)=1 := by rwa [←h1]
  let r := relativePhase X Y
  have h2 : r i j*r j k*conj (r i k)=1 := by
    rw [←hz]
    simp only [r,relativePhase,tri,Obstruction.ratio,hx.herm j k,hy.herm j k,map_mul,
      starRingEnd_self_apply]
    ring
  have h3 : ‖r i k‖=1 := by
    simp [r,relativePhase,hx.unit i k c.1,hy.unit i k c.1]
  apply mul_right_cancel₀ (nz_of_unit (show ‖conj (r i k)‖=1 by rwa [norm_conj]))
  exact h2.trans (unit_cancel h3).symm

theorem switch_away [Fintype T] (hx : Phase X) (hy : Phase Y) (h : AgreeAway X Y m)
    (hp : Pairing m) (hn : 5≤Fintype.card T) :
    ∃ a : T → ℂ, (∀ i, ‖a i‖=1) ∧
      ∀ i j, j≠m i → X i j=a i*Y i j*conj (a j) := by
  obtain ⟨a,ha,he⟩ := (relative_gain hx hy h).potential hp hn
  refine ⟨a,ha,?_⟩
  intro i j h1
  by_cases h2 : i=j
  · subst j;simp [hx.diag,hy.diag]
  have e := he i j ⟨h2,h1⟩
  rw [mul_right_comm (a i),←e,relativePhase,mul_assoc,mul_comm (conj _),
    unit_cancel (hy.unit i j h2),mul_one]

/-- Reversal on all triangles supported on three different pairs. -/
def Reverses (X : T → T → ℂ) (m : Equiv.Perm T) :=
  ∀ i j k, Edge m i j → Edge m i k → Edge m j k →
  tri X i j k= -tri X (m i) (m j) (m k)

def Everywhere (X : T → T → ℂ) (m : Equiv.Perm T) :=
  ∀ i j k, tri X i j k= -tri X (m i) (m j) (m k)

def partnerNeg (X : T → T → ℂ) (m : Equiv.Perm T) (i j : T) : ℂ := -X (m i) (m j)

lemma partner_phase (hx : Phase X) (m : Equiv.Perm T) : Phase (partnerNeg X m) := by
  refine ⟨fun i => by simp [partnerNeg,hx.diag],?_,?_⟩
  · intro i j h
    simp [partnerNeg,hx.unit _ _ (m.injective.ne h)]
  intro i j
  simp [partnerNeg,hx.herm (m i) (m j)]

lemma Reverses.agree (h : Reverses X m) (hp : Pairing m) :
    AgreeAway X (partnerNeg X m) m := by
  intro i j k h1 h2 h3
  rw [h i k j h3 h1 (h2.symm hp)]
  simp [partnerNeg,tri,Obstruction.ratio]

end FHTransfer.Trades
#print axioms FHTransfer.Trades.relative_gain
#print axioms FHTransfer.Trades.switch_away
#print axioms FHTransfer.Trades.partner_phase
#print axioms FHTransfer.Trades.Reverses.agree
