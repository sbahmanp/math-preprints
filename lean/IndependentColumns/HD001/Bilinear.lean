import HD001.Anchors
import HD001.Pathwise

/-!
Chaining signed products. The two processes live on a product, and the
two proxies at every node are functions of their own coordinates.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace Classical

namespace HD001

variable {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {n : ℕ} {K : ℝ} {U : Vec n → Ω → H} {V : Vec n → Ω' → H}
  {P P' : Ω → H} {Q Q' : Ω' → H} {S A : Finset (Vec n)}

omit [IsProbabilityMeasure μ] [BorelSpace H] [SecondCountableTopology H] in
theorem IsProxy.edge (p : IsProxy μ K U S P) (a : IsProxy μ K U A P')
    (hk : 0 < K) (hn : A.Nonempty) (ha : A ⊆ S) (hd : diamF A ≤ diamF S) :
    Weak μ (fun ω => P' ω - P ω) (128*K*diamF S) := by
  obtain ⟨x,hx⟩ := hn
  have hs := diamF_nonneg S
  have ht := diamF_nonneg A
  have he : (fun ω => P' ω - P ω) =
      (fun ω => (P' ω-U x ω) + -(P ω-U x ω)) := by funext; abel
  rw [he]
  apply ((a.dir x hx).add (p.dir x (ha hx)).neg (by positivity) (by positivity)).mono
  linarith [mul_le_mul_of_nonneg_left hd hk.le]

private theorem step_cost {d f g s u K : ℝ} (hk : 0 < K) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : f + s*(1+u)/2 ≤ g) :
    256*K*f*(d+128*K*f) + 128*K*s*(1+u)*(d+128*K*g) ≤
      256*K*g*(d+128*K*g) := by
  have hfg : f ≤ g := by linarith [mul_nonneg hs (by linarith : 0 ≤ 1+u)]
  have hg := hf.trans hfg
  have h1 : d+128*K*f ≤ d+128*K*g :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hfg (by positivity))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 256*K*f)
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 256*K))
    (by positivity : 0 ≤ d+128*K*g)
  linarith

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem one_step {s u g f : ℝ} (hk : 0 < K)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hf : 0 ≤ f)
    (hfg : f+s*(1+u)/2 ≤ g) {X Y P Q P' Q' : H}
    (hi : |⟪X,Y⟫-⟪P',Q'⟫| ≤ 256*K*f*(‖X‖+‖Y‖+128*K*f))
    (hp : ‖P‖ ≤ ‖X‖+96*K*g) (hq : ‖Q'‖ ≤ ‖Y‖+32*K*g)
    (he : |⟪P'-P,Q'⟫| ≤ 128*K*s*(1+u)*‖Q'‖)
    (ht : |⟪P,Q'-Q⟫| ≤ 128*K*s*(1+u)*‖P‖) :
    |⟪X,Y⟫-⟪P,Q⟫| ≤ 256*K*g*(‖X‖+‖Y‖+128*K*g) := by
  rw [show ⟪X,Y⟫-⟪P,Q⟫ = ⟪X,Y⟫-⟪P',Q'⟫ + (⟪P'-P,Q'⟫+⟪P,Q'-Q⟫) by
    rw [inner_sub_left,inner_sub_right]; ring]
  apply (abs_add_le _ _).trans
  apply le_trans _ (step_cost hk (by positivity : 0 ≤ ‖X‖+‖Y‖) hf hs hu hfg)
  refine add_le_add hi ((abs_add_le _ _).trans ((add_le_add he ht).trans ?_))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem product_bound_mono {f g d : ℝ} (hk : 0 < K)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hfg : f ≤ g) :
    256*K*f*(d+128*K*f) ≤ 256*K*g*(d+128*K*g) := by
  have hg := hf.trans hfg
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfg (by positivity))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfg (by positivity)))
    (by positivity) (by positivity)

/-- Child step, retaining enough slack to charge selection only in
the output multiplier. -/
private theorem child_step (hk : 0 < K) (hs : 0 < diamF S)
    (hn : A.Nonempty) (ha : A ⊆ S) (hd : diamF A ≤ diamF S)
    (p : IsProxy μ K U S P) (q : IsProxy ν K V S Q)
    (a : IsProxy μ K U A P') (c : IsProxy ν K V A Q')
    (r : Budget (μ.prod ν))
    (hr : ∀ x ∈ A, ∀ y : Ω × Ω', |⟪U x y.1,V x y.2⟫-⟪P' y.1,Q' y.2⟫| ≤
      256*K*Gcost A (r.cost y)*(‖U x y.1‖+‖V x y.2‖+128*K*Gcost A (r.cost y))) :
    ∃ b : Budget (μ.prod ν), ∀ x ∈ A, ∀ y : Ω × Ω', ∀ z : ℝ, 0 ≤ z →
      Gcost A (b.cost y+3) + diamF S*(1+(b.cost y+3))/2 ≤ Gcost S z →
      |⟪U x y.1,V x y.2⟫-⟪P y.1,Q y.2⟫| ≤
        256*K*Gcost S z*(‖U x y.1‖+‖V x y.2‖+128*K*Gcost S z) := by
  obtain ⟨e,he⟩ := (p.edge a hk hn ha hd).product (ν := ν) (a.meas.sub p.meas) (by positivity) c.meas
  obtain ⟨t,ht⟩ := (q.edge c hk hn ha hd).productRight (μ := μ) (c.meas.sub q.meas) (by positivity) p.meas
  obtain ⟨l,hl⟩ := p.size
  obtain ⟨m,hm⟩ := c.size
  let w := (l.left ν).pair (Budget.right μ m)
  let j := r.pair (e.pair t)
  let b := j.pair w
  refine ⟨b, fun x hx y z hz hstep => ?_⟩
  let u := b.cost y+3
  have hu : 0 ≤ u := by unfold u; linarith [b.nonneg y]
  obtain ⟨hj,hw⟩ := Budget.pair_cost j w y
  obtain ⟨hr1,hr2⟩ := Budget.pair_cost r (e.pair t) y
  obtain ⟨he1,ht1⟩ := Budget.pair_cost e t y
  obtain ⟨hl1,hm1⟩ := Budget.pair_cost (l.left ν) (Budget.right μ m) y
  change l.cost y.1 ≤ w.cost y+1 at hl1
  change m.cost y.2 ≤ w.cost y+1 at hm1
  change r.cost y ≤ j.cost y+1 at hr1
  change (e.pair t).cost y ≤ j.cost y+1 at hr2
  change j.cost y ≤ b.cost y+1 at hj
  change w.cost y ≤ b.cost y+1 at hw
  have hr' : r.cost y ≤ u := by unfold u; linarith
  have he' : e.cost y ≤ u := by unfold u; linarith
  have ht' : t.cost y ≤ u := by unfold u; linarith
  have hl' : l.cost y.1 ≤ u := by unfold u; linarith
  have hm' : m.cost y.2 ≤ u := by unfold u; linarith
  change Gcost A u + diamF S * (1+u)/2 ≤ Gcost S z at hstep
  have hfu := Gcost_nonneg hn hu
  have hg : Gcost A u ≤ Gcost S z := by linarith [mul_nonneg hs.le hu]
  have hgl : Gcost S u ≤ 3 * Gcost S z := by
    have h0 : Fcost S ≤ Gcost S z := le_add_of_nonneg_right (mul_nonneg hs.le hz)
    have hg' : Gcost S u = Fcost S + diamF S * u := rfl
    linarith
  apply one_step hk hs.le hu hfu hstep
  · exact (hr x hx y).trans (product_bound_mono hk (by positivity)
      (Gcost_nonneg hn (r.nonneg _)) (Gcost_mono hr'))
  · apply (hl x (ha hx) y.1).trans
    apply add_le_add le_rfl
    have hi := (Gcost_mono (S := S) hl').trans hgl
    linarith [mul_le_mul_of_nonneg_left hi hk.le]
  · exact (hm x hx y.2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((Gcost_mono hm').trans hg) (by positivity)))
  · exact (he y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl he') (by positivity)) (norm_nonneg _))
  · exact (ht y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ht') (by positivity)) (norm_nonneg _))

theorem bilinear (hU : Process μ K U S) (hV : Process ν K V S) :
    ∀ _ : S.Nonempty, ∀ P Q, IsProxy μ K U S P → IsProxy ν K V S Q →
    ∃ b : Budget (μ.prod ν), ∀ x ∈ S, ∀ y : Ω × Ω',
      |⟪U x y.1,V x y.2⟫-⟪P y.1,Q y.2⟫| ≤
        256*K*Gcost S (b.cost y)*(‖U x y.1‖+‖V x y.2‖+128*K*Gcost S (b.cost y)) := by
  have hk := hU.pos
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hn P Q p q
    rcases eq_or_lt_of_le (diamF_nonneg S) with h0 | hs
    · refine ⟨Budget.basic _, fun x hx y => ?_⟩
      rw [p.rigid h0.symm x hx, q.rigid h0.symm x hx,sub_self,abs_zero]
      have hg := Gcost_nonneg hn ((Budget.basic (μ.prod ν)).nonneg y)
      positivity
    obtain ⟨N,C,hc⟩ := split_exists hs
    have hh (i : ℕ) : ∃ b : Budget (μ.prod ν), i < N →
        ∀ x ∈ C i, ∀ y : Ω × Ω', ∀ z : ℝ, 0 ≤ z →
        Gcost (C i) (b.cost y+3) + diamF S*(1+(b.cost y+3))/2 ≤ Gcost S z →
        |⟪U x y.1,V x y.2⟫-⟪P y.1,Q y.2⟫| ≤
          256*K*Gcost S z*(‖U x y.1‖+‖V x y.2‖+128*K*Gcost S z) := by
      by_cases hi : i < N
      · have hne := hc.nonempty i hi
        obtain ⟨P',a⟩ := (hU.restrict (hc.strict i hi).1).proxy hne
        obtain ⟨Q',c⟩ := (hV.restrict (hc.strict i hi).1).proxy hne
        obtain ⟨r,hr⟩ := ih _ (hc.strict i hi)
          (hU.restrict (hc.strict i hi).1) (hV.restrict (hc.strict i hi).1) hne _ _ a c
        obtain ⟨b,hb⟩ := child_step hk hs hne (hc.strict i hi).1
          (by linarith [hc.small i hi]) p q a c r hr
        exact ⟨b,fun _ => hb⟩
      · exact ⟨Budget.basic _, fun h => False.elim (hi h)⟩
    let b := fun i => (hh i).choose
    let r := Budget.pool b N 0
    refine ⟨r,fun x hx y => ?_⟩
    obtain ⟨i,hi,hx'⟩ := hc.cover x hx
    apply (hh i).choose_spec hi x hx' y _ (r.nonneg _)
    apply hc.step i hi _ _ (r.nonneg _) (by linarith [(b i).nonneg y])
    change (b i).cost y+3 ≤ r.cost y+8+2*logIndex i
    unfold r logIndex
    linarith [Budget.pool_cost b N i hi y]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem normalize_pair {x y v w : H} {t q : ℝ} (ht : 0 ≤ t)
    (h : |⟪x,y⟫-q| ≤ 256*t*(‖x‖+‖y‖+128*t))
    (h' : |⟪v,w⟫-q| ≤ 256*t*(‖v‖+‖w‖+128*t)) :
    |⟪x,y⟫-⟪v,w⟫| ≤ 140000*t*((‖x‖+‖y‖)+(‖v‖+‖w‖)) := by
  let d := (‖x‖+‖y‖)+(‖v‖+‖w‖)
  have hd : 0 ≤ d := by unfold d; positivity
  change _ ≤ 140000*t*d
  rcases le_total d t with hle | hle
  · apply (abs_sub _ _).trans
    apply (add_le_add (abs_real_inner_le_norm x y) (abs_real_inner_le_norm v w)).trans
    have ha : ‖x‖ ≤ t := by
      apply le_trans _ hle
      unfold d
      linarith [norm_nonneg y, norm_nonneg v, norm_nonneg w]
    have hb : ‖v‖ ≤ t := by
      apply le_trans _ hle
      unfold d
      linarith [norm_nonneg y, norm_nonneg x, norm_nonneg w]
    have hc : ‖y‖+‖w‖ ≤ d := by unfold d; linarith [norm_nonneg x,norm_nonneg v]
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg y),
      mul_le_mul_of_nonneg_right hb (norm_nonneg w),mul_le_mul_of_nonneg_left hc ht,
      mul_nonneg ht hd]
  · have hh : |⟪x,y⟫-⟪v,w⟫| ≤ |⟪x,y⟫-q|+|⟪v,w⟫-q| := by
      simpa using abs_sub (⟪x,y⟫-q) (⟪v,w⟫-q)
    apply hh.trans
    apply (add_le_add h h').trans
    have h₁ := mul_le_mul_of_nonneg_left hle ht
    have h₂ := mul_nonneg ht hd
    unfold d at *
    linarith

/-- Uniform normalized increments, even on sets translated arbitrarily
far from zero. Neither process needs to vanish at the origin. -/
theorem pair_budget (hU : Process μ K U S) (hV : Process ν K V S) (hn : S.Nonempty) :
    ∃ b : Budget (μ.prod ν), ∀ x ∈ S, ∀ x' ∈ S, ∀ y : Ω × Ω',
      |⟪U x y.1,V x y.2⟫-⟪U x' y.1,V x' y.2⟫| ≤
        140000*K*Gcost S (b.cost y) *
          ((‖U x y.1‖+‖V x y.2‖)+(‖U x' y.1‖+‖V x' y.2‖)) := by
  have hk := hU.pos
  obtain ⟨P,p⟩ := hU.proxy hn
  obtain ⟨Q,q⟩ := hV.proxy hn
  obtain ⟨r,hr⟩ := bilinear hU hV hn P Q p q
  refine ⟨r,fun x hx x' hx' y => ?_⟩
  have hg := Gcost_nonneg hn (r.nonneg y)
  rw [mul_assoc (140000:ℝ) K]
  apply normalize_pair (q := ⟪P y.1,Q y.2⟫) (by positivity)
  · convert hr x hx y using 1
    ring
  · convert hr x' hx' y using 1
    ring

theorem cross_budget (hU : Process μ K U S) (hV : Process ν K V S)
    (u0 : ∀ ω, U 0 ω = 0) (v0 : ∀ ω, V 0 ω = 0) (h0 : 0 ∈ S) :
    ∃ b : Budget (μ.prod ν), ∀ x ∈ S, ∀ y : Ω × Ω',
      cross (U x y.1) (V x y.2) ≤ 140000*K*Gcost S (b.cost y) := by
  have hn : S.Nonempty := ⟨0,h0⟩
  obtain ⟨b,hb⟩ := pair_budget hU hV hn
  refine ⟨b,fun x hx y => ?_⟩
  have hk := hU.pos
  have hg := Gcost_nonneg hn (b.nonneg y)
  rcases eq_or_lt_of_le (show 0 ≤ ‖U x y.1‖+‖V x y.2‖ by positivity) with h | h
  · rw [cross,← h,div_zero]
    positivity
  rw [cross,div_le_iff₀ h]
  simpa only [u0,v0,inner_zero_left,sub_zero,norm_zero,add_zero] using hb x hx 0 h0 y

theorem cross_square (hU : Process μ K U S) (hV : Process ν K V S)
    (u0 : ∀ ω, U 0 ω = 0) (v0 : ∀ ω, V 0 ω = 0) (h0 : 0 ∈ S)
    {f : Ω × Ω' → ℝ} (hm : Measurable f)
    (hle : ∀ y : Ω × Ω', ∃ x ∈ S, f y = cross (U x y.1) (V x y.2)) :
    Bound (μ.prod ν) (fun y => f y ^ 2) (130 * (140000*K*Fcost S)^2) := by
  obtain ⟨b,hb⟩ := cross_budget hU hV u0 v0 h0
  have hn : S.Nonempty := ⟨0,h0⟩
  have hs := diamF_nonneg S
  have hfs := Fcost_ge hn
  have hF := Fcost_nonneg hn
  have hk := hU.pos
  have h := ((Bound.const (μ.prod ν) 1).add b.avg).mul
    (show 0 ≤ 2 * (140000*K*Fcost S)^2 by positivity)
  apply (h.mono (by ring_nf; exact le_rfl)).subfn (by fun_prop) (fun _ => sq_nonneg _)
  intro y
  obtain ⟨x,hx,he⟩ := hle y
  have h1 := hb x hx y
  rw [he]
  apply (pow_le_pow_left₀ (cross_nonneg _ _) h1 2).trans
  have hc := b.nonneg y
  have hg := Gcost_nonneg hn hc
  have h2 : Gcost S (b.cost y) ≤ Fcost S * (1+b.cost y) := by
    unfold Gcost
    linarith [mul_le_mul_of_nonneg_right (show diamF S ≤ Fcost S by linarith) hc]
  have hi := pow_le_pow_left₀ hg h2 2
  have h3 : (1+b.cost y)^2 ≤ 2*(1+b.raw y) := by
    nlinarith [b.cost_sq_le y,sq_nonneg (1-b.cost y)]
  rw [mul_pow] at hi
  have h4 := hi.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  convert mul_le_mul_of_nonneg_left h4 (sq_nonneg (140000*K)) using 1 <;> ring

end HD001
