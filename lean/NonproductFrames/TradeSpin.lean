import TradeSlice

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Trades
set_option autoImplicit false
set_option maxHeartbeats 2600000

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.PairForm

variable {H : Type} [AddCommGroup H] [DecidableEq H] {A : H → ℂ}

lemma spin_real {x y : Site H} (h : x.1≠y.1)
    (he : spin A x y=1) : shade (A (x.1-y.1))=0 := by
  have hi := congrArg Complex.im he
  unfold shade
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;>
    simp only at h <;> simp [spin,sheet,h,sq] at hi ⊢ <;> linarith

lemma shade_not_zero {v : Fin 8 → ℂ} (hs : Separated v) {i : Fin 8} (h : i.val<4) :
    shade (v i)≠0 := by
  intro he
  have g : v i*v i=v (flip i)*v (flip i) := by
    rw [←hs.closed,←map_mul]
    unfold shade at he
    apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,he,neg_zero]
  have eq := hs.minus i (flip i) h g
  fin_cases i <;> contradiction

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift Skew
variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    {K : Kernel F} {L : Kernel G} {p : Point} {e : Equiv.Perm (Site (F × G))}

lemma spin_ne_one (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    {x y : Site (F × G)} (hx : x.1≠y.1) (he : x.1.2=y.1.2) :
    spin (tile K L (gridA p)) x y≠1 := by
  intro hw
  obtain ⟨i,hi,ht,_⟩ := colors hk hl p (x.1-y.1) (sub_ne_zero.mpr hx)
  have hi' : i.val<4 := (ht.mpr (sub_eq_zero.mpr he)).trans (by decide)
  exact shade_not_zero hs hi' (by rw [←hi];exact spin_real hx hw)

lemma Rival.outside (h : Rival (sheet (tile K L (gridA p))) e)
    (hk : alternating K.p) (hl : alternating L.p) (hs : Separated (palette p))
    (hf : Within e) {x : Site (F × G)} (hx : x.1≠(other e x).1)
    {c : G} (a : x.1.2≠c) (b : (e x).1.2≠c) (z : F × Bool) :
    (sliceAt c z).1≠(other e (sliceAt c z)).1 := by
  have ha := palette_clear hk hl hs
  have h0 : tile K L (gridA p) 0=0 := hollow _ _ _
  have hp := phase_diff ha h0
  have ph : Phase (sheet (tile K L (gridA p))) := by
    rw [exact_companion h0];exact paired_phase hp hp.mirrored
  have co : Coherent (sheet (tile K L (gridA p))) := by
    rw [exact_companion h0];exact paired_coherent hp hp.mirrored
  have hh := h.slice_product ph co hf hx a b z
  intro he
  rw [hf.lift,same_site (h.pairing.other_free _).symm he] at hh
  have h1 : x.1≠(sliceAt c z).1 := fun g => a (congrArg Prod.snd g)
  have h2 : (other e x).1≠(sliceAt c z).1 := fun g => a ((hf x).symm.trans (congrArg Prod.snd g))
  rw [natural_product ha h1 h2] at hh
  exact spin_ne_one hk hl hs hx (hf x).symm hh

end FHTransfer.Trades
#print axioms FHTransfer.Trades.spin_real
#print axioms FHTransfer.Trades.shade_not_zero
#print axioms FHTransfer.Trades.spin_ne_one
#print axioms FHTransfer.Trades.Rival.outside
