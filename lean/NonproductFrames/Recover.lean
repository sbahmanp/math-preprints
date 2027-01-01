import Triangle

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff Real
noncomputable section
namespace FHTransfer.Recognition
set_option autoImplicit false
set_option maxHeartbeats 2400000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

open FHTransfer.Obstruction FHTransfer.Validation.Example


variable {T U : Type}

def Moves (B : T → T → ℂ) (E : U → U → ℂ) (e : T ≃ U) :=
  ∃ a : T → ℂ, (∀ x, ‖a x‖=1) ∧ ∀ x y, B x y=a x*E (e x) (e y)*conj (a y)

def Congruent (B : T → T → ℂ) (E : U → U → ℂ) := ∃ e : T ≃ U, Moves B E e

def tri (B : T → T → ℂ) (x y w : T) : ℂ :=
  Obstruction.ratio B x y w*conj (B x y)

theorem Moves.triangle {B : T → T → ℂ} {E : U → U → ℂ} {e : T ≃ U} (hc : Moves B E e)
    (x y w : T) : tri B x y w=tri E (e x) (e y) (e w) := by
  obtain ⟨a,ha,hs⟩ := hc
  have hm (i : T) : a i*conj (a i)=1 := by rw [Complex.mul_conj',ha]; norm_num
  unfold tri Obstruction.ratio
  rw [hs,hs,hs]
  simp only [map_mul,starRingEnd_self_apply]
  calc
    _ = E (e x) (e w)*conj (E (e y) (e w))*conj (E (e x) (e y))*
      (a x*conj (a x))*(a y*conj (a y))*(a w*conj (a w)) := by ring
    _ = _ := by rw [hm,hm,hm]; ring


variable {G H : Type} [AddCommGroup G] [DecidableEq G]
  [AddCommGroup H] [DecidableEq H]
variable {A : G → ℂ} {D : H → ℂ} {e : Site G ≃ Site H}

def Recurrent (A : G → ℂ) := ∀ x, x≠0 → ∃ y, y≠0 ∧ x≠y ∧ A x=A y

omit [AddCommGroup G] [DecidableEq G] in
lemma same_site {x y : Site G} (hne : x≠y) (he : x.1=y.1) : y=twin x := by
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;> simp_all [twin]

lemma Recurrent.more (hr : Recurrent A) (x z : Site G) (hz : x.1≠z.1) :
    ∃ w : Site G, x.1≠w.1 ∧ z.1≠w.1 ∧ tri (sheet A) x (twin x) z=tri (sheet A) x (twin x) w := by
  obtain ⟨u,hu,hn,he⟩ := hr _ (sub_ne_zero.mpr hz)
  have hx : x.1≠x.1-u := by intro h;exact hu (by simpa [←h] using sub_sub_cancel x.1 u |>.symm)
  have hn' : z.1≠x.1-u := by intro h;exact hn (by rw [h,sub_sub_cancel])
  refine ⟨(x.1-u,z.2),hx,hn',?_⟩
  rcases x with ⟨x,_|_⟩ <;> rcases z with ⟨z,_|_⟩ <;>
    simp only at hz hx he <;> simp [tri,Obstruction.ratio,twin,sheet,hz,hx,he]

lemma exceptional (hd : Clear D) {x y w : Site H} (hxy : x.1≠y.1)
    (hx : x≠w) (hy : y≠w) (h : tri (sheet D) x y (twin x)=tri (sheet D) x y w) :
    w=twin x := by
  have hn : ‖sheet D x y‖=1 := (hd.signed hxy).norm hd
  have nz : conj (sheet D x y)≠0 := by intro hz; rw [←norm_conj,hz,norm_zero] at hn; norm_num at hn
  have he := mul_right_cancel₀ nz h
  rcases hd.only hxy he with h1|h2
  · exact same_site hx h1
  rw [same_site hy h2] at he
  exact False.elim (hd.different hxy he)


/-- A comparison can either preserve all triple products or conjugate
all of them. -/
def tone (b : Bool) (x : ℂ) := if b then conj x else x

lemma tone_real (b : Bool) (x : ℂ) : (tone b x).re=x.re := by cases b <;> simp [tone]
lemma tone_inj (b : Bool) : Function.Injective (tone b) := by
  intro x y h
  have h' := congrArg (tone b) h
  cases b <;> simpa [tone] using h'

def Tracks (b : Bool) (A : G → ℂ) (D : H → ℂ) (e : Site G ≃ Site H) :=
  ∀ x y z, tri (sheet A) x y z=tone b (tri (sheet D) (e x) (e y) (e z))

lemma Moves.tracks (hc : Moves (sheet A) (sheet D) e) : Tracks false A D e :=
  fun x y z => hc.triangle x y z

variable {b : Bool}

/-- A switching must pair twins, recognized from singleton triple values. -/
theorem Tracks.twins (hc : Tracks b A D e) (hr : Recurrent A) (hd : Clear D)
    (x : Site G) : e (twin x)=twin (e x) := by
  apply same_site (e.injective.ne (twin_ne_self x).symm)
  by_contra h
  let z := e.symm (twin (e x))
  have hz : e z=twin (e x) := by simp [z]
  have ha : x.1≠z.1 := by
    intro he
    have hn : x≠z := by intro hx; rw [←hx] at hz;exact twin_ne_self _ hz.symm
    apply h
    rw [←same_site hn he,hz]
    rfl
  obtain ⟨w,hw,hdw,ht⟩ := hr.more x z ha
  rw [hc x (twin x) z,hc x (twin x) w,hz] at ht
  have h1 : e x≠e w := e.injective.ne (fun hx => hw (congrArg Prod.fst hx))
  have h2 : e (twin x)≠e w := e.injective.ne (fun hx => hw (show (twin x).1=w.1 from congrArg Prod.fst hx))
  have he := exceptional hd h h1 h2 (tone_inj b ht)
  exact hdw (congrArg Prod.fst (e.injective (hz.trans he.symm)))

lemma Tracks.distinct (hc : Tracks b A D e) (hr : Recurrent A) (hd : Clear D)
    {x y : Site G} (hxy : x.1≠y.1) : (e x).1≠(e y).1 := by
  intro he
  have h := same_site (e.injective.ne (fun h => hxy (congrArg Prod.fst h))) he
  rw [←hc.twins hr hd] at h
  exact hxy (show (twin x).1=y.1 from congrArg Prod.fst (e.injective h.symm))

/-- A real-valued invariant independent of the two sheet choices. -/
def shade (z : ℂ) := (z*z).im

lemma tri_value {x y : Site G} (h : x.1≠y.1) :
    (tri (sheet A) x (twin x) y).re=shade (A (x.1-y.1)) := by
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;>
    simp only at h <;> simp [tri,Obstruction.ratio,twin,sheet,h,shade] <;> ring

theorem Tracks.value (hc : Tracks b A D e) (hr : Recurrent A) (hd : Clear D)
    {x y : Site G} (hxy : x.1≠y.1) :
    shade (A (x.1-y.1))=shade (D ((e x).1-(e y).1)) := by
  rw [←tri_value hxy,hc x (twin x) y,tone_real,hc.twins hr hd,tri_value (hc.distinct hr hd hxy)]

end FHTransfer.Recognition
#print axioms FHTransfer.Recognition.Moves.triangle
#print axioms FHTransfer.Recognition.same_site
#print axioms FHTransfer.Recognition.Recurrent.more
#print axioms FHTransfer.Recognition.exceptional
#print axioms FHTransfer.Recognition.Tracks.twins
#print axioms FHTransfer.Recognition.Tracks.distinct
#print axioms FHTransfer.Recognition.tri_value
#print axioms FHTransfer.Recognition.Tracks.value
#print axioms FHTransfer.Recognition.tone_real
#print axioms FHTransfer.Recognition.tone_inj
#print axioms FHTransfer.Recognition.Moves.tracks
