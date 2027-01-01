import TradeEnergy

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {T : Type} [Fintype T]
variable {X Y : Matrix T T ℂ}

open scoped Classical

def changes (X Y : Matrix T T ℂ) (i : T) : Finset T :=
  Finset.univ.filter (fun j => X i j≠Y i j)

def active (X Y : Matrix T T ℂ) : Finset T :=
  Finset.univ.filter (fun i => (changes X Y i).Nonempty)

def distance (X Y : Matrix T T ℂ) : ℕ :=
  ∑ i, (changes X Y i).card

lemma changed {i j : T} : j∈changes X Y i ↔ X i j≠Y i j := by simp [changes]

lemma affected {i : T} : i∈active X Y ↔ (changes X Y i).Nonempty := by simp [active]

lemma affected_ne {i j : T} (h : X i j≠Y i j) : i∈active X Y :=
  affected.mpr ⟨j,changed.mpr h⟩

lemma active_nonempty (h : X≠Y) : (active X Y).Nonempty := by
  by_contra hh
  apply h
  ext i j
  by_contra he
  exact hh ⟨i,affected_ne he⟩

lemma active_sum (X Y : Matrix T T ℂ) : distance X Y=∑ i ∈ active X Y, (changes X Y i).card := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  simpa [affected,Finset.not_nonempty_iff_eq_empty] using h

lemma least_support (h : X≠Y) :
    ∃ r ∈ active X Y, ∀ s ∈ active X Y, (changes X Y r).card≤(changes X Y s).card :=
  Finset.exists_min_image (active X Y) (fun i => (changes X Y i).card) (active_nonempty h)

lemma lower_count {b : ℕ} (h : ∀ s ∈ active X Y, b≤(changes X Y s).card) :
    (active X Y).card*b≤distance X Y := by
  rw [active_sum]
  simpa using (Finset.sum_le_sum h)

def discrepancy (X Y : Matrix T T ℂ) (i : T) : T → ℂ :=
  fun j => conj (X i j-Y i j)

lemma discrepancy_pos {i : T} (hi : i∈active X Y) :
    0<energy (discrepancy X Y i) := by
  obtain ⟨j,hj⟩ := affected.mp hi
  apply energy_pos (i:=j)
  exact (map_ne_zero _).mpr (sub_ne_zero.mpr (changed.mp hj))

lemma discrepancy_on (X Y : Matrix T T ℂ) (i j : T) (hj : j∉changes X Y i) :
    discrepancy X Y i j=0 := by
  simp only [changed,ne_eq,not_not] at hj
  simp [discrepancy,hj]

lemma image_on (h : X*Xᴴ=Y*Yᴴ) (i j : T) (hj : j∉active X Y) :
    (X *ᵥ discrepancy X Y i) j=0 := by
  have he (k : T) : X j k=Y j k := by
    by_contra hh
    exact hj (affected_ne hh)
  have hh := congrArg (fun M : Matrix T T ℂ => M j i) h
  simp only [mul_apply,conjTranspose_apply,Complex.star_def,he] at hh
  simp only [mulVec,dotProduct,discrepancy,map_sub,mul_sub,Finset.sum_sub_distrib,he,hh,sub_self]

variable [DecidableEq T] {w : ℕ}

lemma trade_energy (h : Xᴴ*X=(w:ℂ) • (1:Matrix T T ℂ)) (g : X*Xᴴ=Y*Yᴴ)
    {i : T} (hi : i∈active X Y) :
    (w:ℝ)≤∑ a ∈ active X Y, ∑ b ∈ changes X Y i, ‖X a b‖^2 :=
  rectangle_energy h (image_on g i) (discrepancy_on X Y i) (discrepancy_pos hi)

end FHTransfer.Trades
#print axioms FHTransfer.Trades.changed
#print axioms FHTransfer.Trades.affected
#print axioms FHTransfer.Trades.affected_ne
#print axioms FHTransfer.Trades.active_nonempty
#print axioms FHTransfer.Trades.active_sum
#print axioms FHTransfer.Trades.least_support
#print axioms FHTransfer.Trades.lower_count
#print axioms FHTransfer.Trades.discrepancy_pos
#print axioms FHTransfer.Trades.discrepancy_on
#print axioms FHTransfer.Trades.image_on
#print axioms FHTransfer.Trades.trade_energy
