import RateOrder

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Branches
set_option autoImplicit false
set_option maxHeartbeats 450000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example
open FHTransfer.Recognition FHTransfer.Family
open Skew.Side


variable {h : ℝ} {d : Data h} {g : Graphs}

lemma eq_square_apart {u v f g : ℝ → ℝ} {a : ℝ} (ha : a≠0)
    (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) (h0 : u 0=a) (h1 : v 0=a)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (h2 : f 0≠g 0)
    (h3 : ∀ᶠ r in 𝓝 (0:ℝ), u r-a=r*f r)
    (h4 : ∀ᶠ r in 𝓝 (0:ℝ), v r-a=r*g r) :
    ∀ᶠ r in 𝓝 (0:ℝ), r≠0 → u r^2≠v r^2 := by
  have ht : u 0≠ -v 0 := by intro h;apply ha;linarith only [h,h0,h1]
  filter_upwards [keep_ne hu hv.neg ht,keep_ne hf hg h2,h3,h4] with r he hne h5 h6
  intro hr hsq
  have hk := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right he
  exact hne (mul_left_cancel₀ hr (h5.symm.trans ((congrArg (fun z : ℝ => z-a) hk).trans h6)))

lemma Covers.separate (cg : Covers d g) (hh : Range h) {j k : Ind} (hne : j≠k) :
    ∀ᶠ r in 𝓝 (0:ℝ), r≠0 → Family.delta (point h g j r)^2≠Family.delta (point h g k r)^2 := by
  rcases j with ⟨s,e,i⟩
  rcases k with ⟨t,f,j⟩
  have hm := cg.value_cont s e i
  have hn := cg.value_cont t f j
  by_cases hst : s=t
  · subst t
    have hr : speed d g (s,e,i) 0≠speed d g (s,f,j) 0 := by
      rw [cg.speed_origin hh s e i,cg.speed_origin hh s f j]
      intro he
      obtain ⟨rfl,rfl⟩ := slope_separate d hh (s:=s) (e:=e) (f:=f) (i:=i) (k:=j) he
      exact hne rfl
    have ht : baseValue d s≠0 := mul_ne_zero (hh.valid s).1 (d s).up.ne'
    exact eq_square_apart ht hm hn (cg.initial s e i) (cg.initial s f j)
      (cg.speed_cont hh s e i) (cg.speed_cont hh s f j) hr
      (cg.increment hh s e i) (cg.increment hh s f j)
  have hx : Family.delta (point h g (s,e,i) 0)^2≠Family.delta (point h g (t,f,j) 0)^2 := by
    rw [cg.initial s e i,cg.initial t f j]
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact (base_strict d hh).ne
    · exact (base_strict d hh).ne'
    exact (hst rfl).elim
  have he := keep_ne (hm.pow 2) (hn.pow 2) hx
  exact he.mono (fun _ h' _ => h')

end FHTransfer.Branches
#print axioms FHTransfer.Branches.eq_square_apart
#print axioms FHTransfer.Branches.Covers.separate
