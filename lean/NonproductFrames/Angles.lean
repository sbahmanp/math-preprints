import Angular

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

variable {T B A C u v w : ℝ}
namespace Regular
variable (f : Regular T B A C)
include f

lemma ttz (hu : SignPair T u) (hv : SignPair T v) (hw : SignPair (π/2-B) w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have l := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have ha := abs_nonneg A
  have hc := abs_nonneg C
  have aux (p q : ℝ) (hx : SignPair T p) (hy : SignPair T q) : Visible (p+q+(π/2-B)) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact large (by linarith) (by linarith)
    · exact edge (by linarith) (by linarith) (by intro e; apply f.z0; linarith)
    · exact edge (by linarith) (by linarith) (by intro e; apply f.z0; linarith)
    · exact small (by linarith) (by linarith)
  rcases hw with rfl|rfl
  · exact aux _ _ hu hv
  exact (aux _ _ hu.opp hv.opp).negate (by ring)

lemma tzz (hu : SignPair T u) (hv : SignPair (π/2-B) v) (hw : SignPair (π/2-B) w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have l := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have ha := abs_nonneg A
  have hc := abs_nonneg C
  have aux (p q : ℝ) (hx : SignPair (π/2-B) p) (hy : SignPair (π/2-B) q) :
      Visible (T+p+q) := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact large (by linarith) (by linarith)
    · exact small (by linarith) (by linarith)
    · exact small (by linarith) (by linarith)
    · exact (large (x:= -(T+ -(π/2-B)+ -(π/2-B))) (by linarith) (by linarith)).negate (by ring)
  rcases hu with rfl|rfl
  · exact aux _ _ hv hw
  exact (aux _ _ hv.opp hw.opp).negate (by ring)

lemma tti (hu : SignPair T u) (hv : SignPair T v) (hw : Offset A C w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have l := f.low
  have h0 := abs_nonneg B
  have hp := Real.pi_pos
  have hj (q : ℝ) (hq : Offset A C q) : Visible (T+T+q) := by
    have ⟨a,b⟩ := hq.bounds
    apply edge (by linarith) (by linarith)
    intro e
    apply f.jump _ hq.opp
    linarith
  obtain ⟨a,b⟩ := hw.bounds
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact hj _ hw
  · exact small (by linarith) (by linarith)
  · exact small (by linarith) (by linarith)
  exact (hj _ hw.opp).negate (by ring)

lemma zzi (hu : SignPair (π/2-B) u) (hv : SignPair (π/2-B) v) (hw : Offset A C w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have l := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have hf (q : ℝ) (hq : Offset A C q) : Visible ((π/2-B)+(π/2-B)+q) := by
    obtain ⟨a,b⟩ := hq.bounds
    exact large (by linarith) (by linarith)
  obtain ⟨a,b⟩ := hw.bounds
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact hf _ hw
  · exact small (by linarith) (by linarith)
  · exact small (by linarith) (by linarith)
  exact (hf _ hw.opp).negate (by ring)

lemma tzi (hu : SignPair T u) (hv : SignPair (π/2-B) v) (hw : Offset A C w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have l := f.low
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have hf (p q : ℝ) (hx : SignPair (π/2-B) p) (hq : Offset A C q) :
      Visible (T+p+q) := by
    obtain ⟨a,b⟩ := hq.bounds
    rcases hx with rfl|rfl
    · exact large (by linarith) (by linarith)
    exact small (by linarith) (by linarith)
  rcases hu with rfl|rfl
  · exact hf _ _ hv hw
  exact (hf _ _ hv.opp hw.opp).negate (by ring)

lemma tii (hu : SignPair T u) (hv : Offset A C v) (hw : Offset A C w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have ht := f.low
  have hb := abs_nonneg B
  have hp := Real.pi_pos
  have ha := le_abs_self A
  have hc := le_abs_self C
  have hd := neg_le_abs C
  have aux (m n : ℝ) (hm : Offset A C m) (hn : Offset A C n) :
      Visible (T+m+n) := by
    obtain ⟨x1,x2⟩ := hm.bounds
    obtain ⟨y1,y2⟩ := hn.bounds
    have lo : -(π/2)<T+m+n := by linarith
    rcases f.gap with hl|hl
    · exact small lo (by linarith)
    have split (z : ℝ) (hz : Offset A C z) : z≤|C| ∨ A-|C|≤z := by
      have hp' : 0<A := by linarith [abs_nonneg A]
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (abs_nonneg C)
      · right; linarith
      · right; linarith
      · left; linarith
      left; linarith
    rcases split _ hm with a|a
    · exact small lo (by linarith)
    rcases split _ hn with b|b
    · exact small lo (by linarith)
    exact large (by linarith) (by linarith)
  rcases hu with rfl|rfl
  · exact aux _ _ hv hw
  exact (aux _ _ hv.opp hw.opp).negate (by ring)

lemma zii (hu : SignPair (π/2-B) u) (hv : Offset A C v) (hw : Offset A C w) :
    Visible (u+v+w) := by
  have h := f.high
  have he := f.span
  have hc0 := abs_nonneg C
  have ha0 := abs_nonneg A
  have ht := f.basic.1
  have hp := Real.pi_pos
  have hb := le_abs_self B
  have hb' := neg_le_abs B
  have hf (p q : ℝ) (hx : Offset A C p) (hq : Offset A C q) :
      Visible ((π/2-B)+p+q) := by
    obtain ⟨a,b⟩ := hx.bounds
    obtain ⟨c,d⟩ := hq.bounds
    apply edge (by linarith) (by linarith)
    intro e
    apply f.avoid _ _ hx hq
    linarith
  rcases hu with rfl|rfl
  · exact hf _ _ hv hw
  exact (hf _ _ hv.opp hw.opp).negate (by ring)

lemma iii (hu : Offset A C u) (hv : Offset A C v) (hw : Offset A C w) :
    Visible (u+v+w) := by
  have h := f.basic.2.2.2.2
  have hb := abs_nonneg B
  obtain ⟨a,b⟩ := hv.bounds
  obtain ⟨c,d⟩ := hw.bounds
  obtain ⟨e,g⟩ := hu.bounds
  exact small (by linarith) (by linarith)

lemma triple (hu : Angle T B A C u) (hv : Angle T B A C v) (hw : Angle T B A C w) :
    Visible (u+v+w) := by
  rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> rcases hw with hw|hw|hw
  · exact f.triple_t hu hv hw
  · exact f.ttz hu hv hw
  · exact f.tti hu hv hw
  · exact (f.ttz hu hw hv).change (by ring)
  · exact f.tzz hu hv hw
  · exact f.tzi hu hv hw
  · exact (f.tti hu hw hv).change (by ring)
  · exact (f.tzi hu hw hv).change (by ring)
  · exact f.tii hu hv hw
  · exact (f.ttz hv hw hu).change (by ring)
  · exact (f.tzz hv hu hw).change (by ring)
  · exact (f.tzi hv hu hw).change (by ring)
  · exact (f.tzz hw hu hv).change (by ring)
  · exact f.triple_z hu hv hw
  · exact f.zzi hu hv hw
  · exact (f.tzi hw hu hv).change (by ring)
  · exact (f.zzi hu hw hv).change (by ring)
  · exact f.zii hu hv hw
  · exact (f.tti hv hw hu).change (by ring)
  · exact (f.tzi hv hw hu).change (by ring)
  · exact (f.tii hv hu hw).change (by ring)
  · exact (f.tzi hw hv hu).change (by ring)
  · exact (f.zzi hv hw hu).change (by ring)
  · exact (f.zii hv hu hw).change (by ring)
  · exact (f.tii hw hu hv).change (by ring)
  · exact (f.zii hw hu hv).change (by ring)
  · exact f.iii hu hv hw

lemma pair (hu : Angle T B A C u) (hv : Angle T B A C v) :
    Visible (u-v) := by
  simpa only [add_zero,sub_eq_add_neg] using
    f.triple hu hv.opp (Or.inr (Or.inr offset_zero) : Angle T B A C 0)

end Regular

end FHTransfer.Family
#print axioms FHTransfer.Family.Regular.triple
#print axioms FHTransfer.Family.Regular.pair
