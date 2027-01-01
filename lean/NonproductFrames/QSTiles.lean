import QSpins
import QSRaw

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Skew
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : Kernel F) (L : Kernel G)

lemma hollow (p : Point) : tile K L (gridA p) 0=0 := by rw [origin]; simp [gridA]

lemma first_phase (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (hp : UnitPairs p) (x : F × G) (hx : x≠0) : ‖tile K L (gridA p) x‖=1 := by
  rcases x with ⟨x,y⟩
  by_cases h : x=0
  · subst x
    have e : y≠0 := by intro a; subst y; exact hx rfl
    rw [second_value K L _ e]
    exact rotate_odd hp.w (L.unit y e) (odd_value L hl y)
  by_cases e : y=0
  · subst y
    rw [first_value K L _ h]
    exact rotate_odd hp.x (K.unit x h) (odd_value K hk x)
  rw [outer_value K L _ h e]
  have hf := rotate_odd hp.a (K.unit x h) (odd_value K hk x)
  have hg := rotate_odd hp.c (L.unit y e) (odd_value L hl y)
  refine Eq.trans (congrArg norm ?_) (norm_prod hf hg)
  simp [gridA]
  ring

def mirror (p : Point) : Point := ![p 0,-p 1,p 2,-p 3,p 4,-p 5,p 6,-p 7]

lemma phase (hk : alternating K.p) (hl : alternating L.p)
    {p : Point} (hp : UnitPairs p) (x : F × G) :
    ‖joint K L (gridB p) (gridD p) x‖=1 := by
  by_cases hx : x=0
  · subst x
    simp [joint,origin,gridB,gridD]
  have hs : UnitPairs (mirror p) := by
    constructor <;> simp [mirror,hp.x,hp.w,hp.a,hp.c]
  have hh : gridB p=gridA (mirror p) := by simp [gridB,gridA,mirror]
  rw [joint,hh,show gridD p=baseGrid 1 by rfl,tile_base]
  simpa [delta,hx] using first_phase K L hk hl hs x hx

theorem realize (hk : alternating K.p) (hl : alternating L.p) {p : Point}
    (hp : UnitPairs p) (he : energy (Fintype.card F) (Fintype.card G) p=
      baseGrid (2*(Fintype.card F:ℝ)*Fintype.card G-1)) : Generated (F × G) :=
  generate K L (hollow K L p) (first_phase K L hk hl hp) (phase K L hk hl hp) he

end Skew

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.first_phase
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.phase
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.realize
#print axioms FHTransfer.Bridge.Deform.PairsLift.Skew.hollow
