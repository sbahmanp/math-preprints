import Witness497

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The dimension, number of columns, conference square and obstruction refer to the same
    two-circulant Gram matrix. The explicit phase and character formula is concrete_994. -/
theorem frame_497 :
    ∃ (u v : ZMod 497 → ℂ) (B : Matrix (Site (ZMod 497)) (Site (ZMod 497)) ℂ),
      ETF (synth u v) ∧ ExactGram u v B ∧ Conference B ∧
      Primitive B ∧ ¬HasProduct B ∧ B*B=(993:ℂ) • (1:Matrix (Site (ZMod 497)) (Site (ZMod 497)) ℂ) ∧
      Fintype.card (ZMod 497)=497 ∧ Fintype.card (ZMod 497 ⊕ ZMod 497)=994 ∧
      ∀ s t, s≠t → ‖ip (synth u v s) (synth u v t)‖=1/Real.sqrt 993 := by
  obtain ⟨θ,K,L,_,_,_,_,u,v,hf,hg,hc,hp,hk⟩ := concrete_994
  obtain ⟨hd,hn,hm,hs⟩ := counts
  refine ⟨u,v,_,hf,hg,hc,hp,hk,?_,hd,hm,?_⟩
  · have he := hc.square
    rw [hn] at he
    rw [show ((994:ℕ):ℂ)-1=993 by norm_num] at he
    exact he
  intro s t h
  rw [hf.equal s t h,hs]

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.frame_497
