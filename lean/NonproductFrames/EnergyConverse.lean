import Witness497

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {a : G → ℂ}

omit [Fintype G] in
lemma mate_entry (hz : a 0=0) (x y : G) :
    sheet a (x,false) (y,true)=mate a (x-y) := by
  by_cases hxy : x=y
  · subst y
    simp [sheet,mate,delta,hz]
  simp [sheet,mate,delta,sub_eq_zero,hxy]

omit [Fintype G] in
lemma reflected_entry (ha : reflected a=a) (hz : a 0=0) (y : G) :
    sheet a (y,true) (0,false)=reflected (mate a) y := by
  by_cases hy : y=0
  · subst y
    simp [sheet,mate,delta,hz,reflected]
  simp [sheet,mate,delta,hy,reflected,refl_entry ha]

lemma square_identity (ha : reflected a=a) (hz : a 0=0) (x : G) :
    (twoSheet a*twoSheet a) (x,false) (0,false)=(selfSquare a+corr (mate a)) x := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Pi.add_apply,selfSquare,corr,conv_sum,conv_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.sum_bool,add_comm]
  change sheet a (x,false) (y,false)*sheet a (y,false) (0,false)+
    sheet a (x,false) (y,true)*sheet a (y,true) (0,false)=_
  rw [mate_entry hz,reflected_entry ha hz]
  simp [sheet]

theorem conference_energy (ha : reflected a=a) (hz : a 0=0) (hc : Conference (twoSheet a)) :
    selfSquare a+corr (mate a)=(2*(Fintype.card G:ℂ)-1) • delta G := by
  funext x
  rw [←square_identity ha hz,hc.square,Matrix.smul_apply,Matrix.one_apply,Pi.smul_apply,
    Fintype.card_prod,Fintype.card_bool]
  simp [delta,mul_comm]

theorem energy_realization (ha : reflected a=a) (hz : a 0=0)
    (hu : ∀ i,i≠0 → ‖a i‖=1)
    (he : selfSquare a+corr (mate a)=(2*(Fintype.card G:ℂ)-1) • delta G) :
    ∃ u v : G → ℂ, ETF (synth u v) ∧ ExactGram u v (twoSheet a) := by
  have hm (x : G) : ‖mate a x‖=1 := by
    by_cases hx : x=0
    · simp [mate,delta,hx,hz]
    simp [mate,delta,hx,hu _ hx]
  obtain ⟨u,v,h⟩ := synthesize ha he
  exact ⟨u,v,gram_etf h hz hu hm,exact_gram ha hz h⟩

theorem energy_iff_conference (ha : reflected a=a) (hz : a 0=0)
    (hu : ∀ i,i≠0 → ‖a i‖=1) :
    selfSquare a+corr (mate a)=(2*(Fintype.card G:ℂ)-1) • delta G ↔
      Conference (twoSheet a) := by
  refine ⟨?_,conference_energy ha hz⟩
  intro he
  obtain ⟨u,v,hf,hg⟩ := energy_realization ha hz hu he
  exact conference_of_gram hf hg

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.mate_entry
#print axioms FHTransfer.Obstruction.reflected_entry
#print axioms FHTransfer.Obstruction.square_identity
#print axioms FHTransfer.Obstruction.conference_energy
#print axioms FHTransfer.Obstruction.energy_realization
#print axioms FHTransfer.Obstruction.energy_iff_conference
