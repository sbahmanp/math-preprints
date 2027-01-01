import Direction
import Ordinary
import QSEnergy
import Balances
import Mathlib.Topology.Order.Compact

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Family
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Validation.Example
open FHTransfer.Obstruction

def box : Set Parameter :=
  (Set.Icc (0:ℝ) 2 ×ˢ Set.Icc (0:ℝ) 1) ∩ {w | H w≤2/5 ∨ H w∈Set.Icc (1/2:ℝ) (3/5)} ∩ {w | R w≤1}

lemma box_compact : IsCompact box := by
  have hh : Continuous H := by unfold H;fun_prop
  have hs : IsClosed {w | H w≤2/5 ∨ H w∈Set.Icc (1/2:ℝ) (3/5)} :=
    (isClosed_le hh continuous_const).union (isClosed_Icc.preimage hh)
  exact ((isCompact_Icc.prod isCompact_Icc).inter_right hs).inter_right
    (isClosed_le (show Continuous R by unfold R;fun_prop) continuous_const)

lemma nonnegative {w : Parameter} (hw : w∈box) : 0≤H w ∧ 0≤R w := by
  obtain ⟨⟨⟨⟨ht,_⟩,⟨hs,hb⟩⟩,_⟩,_⟩ := hw
  exact ⟨mul_nonneg ht (sub_nonneg.mpr hb),mul_nonneg ht hs⟩

/-- Every boundary point has a whole neighborhood with a separated solution
whenever the original two parameters are positive. -/
theorem boundary {w : Parameter} (hw : w∈box) (h0 : H w*R w=0) :
    ∀ᶠ z in 𝓝 w, Solved z := by
  obtain ⟨hh,hr⟩ := nonnegative hw
  rcases lt_or_eq_of_le hr with hp|h
  · exact top_patch ((mul_eq_zero.mp h0).resolve_right hp.ne') hp hw.2
  have hz : R w=0 := h.symm
  by_cases hs : w.2=1/2 ∨ w.2=2/3
  · have ht : w.1=0 :=
      (mul_eq_zero.mp (show w.1*w.2=0 from hz)).resolve_right
        (by rcases hs with h|h <;> linarith)
    have he : ((0:ℝ),w.2)=w := Prod.ext ht.symm rfl
    exact he ▸ Inner.patch hs
  · exact Outer.patch hw.1.1.2.2 hh hw.1.2 hz (not_or.mp hs).1 (not_or.mp hs).2

theorem uniform_window :
    ∃ ε>0, ∀ w∈box, H w*R w<ε → Solved w := by
  let S := interior {z | Solved z}
  have hc : IsCompact (box ∩ Sᶜ) := box_compact.inter_right isOpen_interior.isClosed_compl
  have hp : ∀ z∈box ∩ Sᶜ, 0<H z*R z := by
    intro z hz
    obtain ⟨a,b⟩ := nonnegative hz.1
    refine lt_of_le_of_ne (mul_nonneg a b) ?_
    intro he
    exact hz.2 (mem_interior_iff_mem_nhds.mpr (boundary hz.1 he.symm))
  have hd : Continuous (fun z => H z*R z) := by unfold H R;fun_prop
  obtain ⟨ε,he,hu⟩ := hc.exists_forall_le' hd.continuousOn hp
  refine ⟨ε,he,?_⟩
  intro w hw hs
  have hg : w∈S := by
    by_contra h
    exact hs.not_ge (hu w ⟨hw,h⟩)
  exact interior_subset hg

theorem small_product :
    ∃ ε>0, ∀ h r : ℝ, 0<h → (h≤2/5 ∨ h∈Set.Icc (1/2:ℝ) (3/5)) → 0<r → r≤1 → h*r<ε →
      ∃ p : Point, system h r p=0 ∧ Free (rescale h r p) := by
  obtain ⟨ε,he,hu⟩ := uniform_window
  refine ⟨ε,he,?_⟩
  intro h r hh hb hr hl ht
  let w : Parameter := (h+r,r/(h+r))
  have hs : 0<h+r := by positivity
  have e : R w=r := mul_div_cancel₀ r hs.ne'
  have f : H w=h := by
    have he' : H w+R w=h+r := by unfold H R w;dsimp;ring
    linarith
  have hw : w∈box := by
    refine ⟨⟨⟨⟨hs.le,?_⟩,⟨div_nonneg hr.le hs.le,?_⟩⟩,?_⟩,e.le.trans hl⟩
    · change h+r≤2
      rcases hb with a|⟨a,b⟩ <;> linarith
    · exact (div_le_one hs).mpr (by linarith)
    change H w≤2/5 ∨ H w∈Set.Icc (1/2:ℝ) (3/5)
    rwa [f]
  have ha := hu w hw (by rwa [f,e]) (f.symm ▸ hh) (e.symm ▸ hr)
  simpa only [equations,physical,f,e] using ha

lemma physical_balances {m n h r : ℝ} (hh : 0<h) (hr : 0<r)
    (hm : m*h^2=1) (hn : n*(r^2*h^2)=1) {p : Point} (he : system h r p=0) :
    balances m n (rescale h r p)=0 := by
  have ht := exact_energy hh hr hm hn he
  rw [expand_balances _ _ (circles he)] at ht
  simp only [table,baseGrid,Prod.mk.injEq] at ht
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp ht.1.2.1).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp ht.2.1.1).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp ht.2.1.2.1).resolve_left (by norm_num)
  exact (mul_eq_zero.mp ht.2.2.2.2).resolve_left (by norm_num)

/-- Uniform solvability and full phase separation. The smaller parameter
may be fixed or unbounded. No lower bound on m/n enters the theorem. -/
theorem uniform_balances :
    ∃ N : ℕ, ∀ m n : ℕ, (m=3 ∨ 7≤m) → m≤n → N<n → ∃ p : Point,
      UnitPairs p ∧ balances m n p=0 ∧ Separated (palette p) := by
  obtain ⟨ε,he,h⟩ := small_product
  obtain ⟨N,hN⟩ := small_height he
  refine ⟨N,?_⟩
  intro m n hm hm' hn
  have mp : 0<m := by omega
  have np := mp.trans_le hm'
  have u := height_pos mp
  have v := ratio_pos mp np
  have hd : height m≤2/5 ∨ height m∈Set.Icc (1/2:ℝ) (3/5) := by
    rcases hm with h3|h7
    · right
      have hx := height_sq mp
      rw [h3] at hx u ⊢
      norm_num at hx
      constructor <;> nlinarith only [hx,u]
    left
    have hl : (7:ℝ)≤m := by exact_mod_cast h7
    nlinarith only [height_sq mp,mul_le_mul_of_nonneg_right hl (sq_nonneg (height m))]
  have hv : PairsLift.ratio m n≤1 := by
    have ha : (m:ℝ)/n≤1 := (div_le_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast hm')
    simpa [PairsLift.ratio] using Real.sqrt_le_sqrt ha
  have hw : height m*PairsLift.ratio m n=height n := by
    have hx : (height m*PairsLift.ratio m n)^2=height n^2 := by
      apply mul_left_cancel₀ (show (n:ℝ)≠0 by positivity)
      rw [mul_pow,mul_comm (height m^2),second_sq mp np,height_sq np]
    nlinarith only [hx,mul_pos u v,height_pos np]
  obtain ⟨p,hp,hq⟩ := h _ _ u hd v hv (by rw [hw]; exact (le_abs_self _).trans_lt (hN n hn))
  exact ⟨rescale _ _ p,circles hp,physical_balances u v (height_sq mp) (second_sq mp np) hp,
    hq.separated (circles hp)⟩

end FHTransfer.Family
#print axioms FHTransfer.Family.box_compact
#print axioms FHTransfer.Family.boundary
#print axioms FHTransfer.Family.uniform_window
#print axioms FHTransfer.Family.small_product
#print axioms FHTransfer.Family.physical_balances
#print axioms FHTransfer.Family.uniform_balances
