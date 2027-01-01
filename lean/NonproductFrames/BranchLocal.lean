import QLocal

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000


abbrev Ambient (n : ℕ) := (ℝ × ℝ) × Space n
abbrev System (n : ℕ) := ℝ → ℝ → Space n → Space n

variable {n : ℕ}
def path (p u : Space n) (s : ℝ) := p+s • u

@[simp] lemma path_zero (p u : Space n) : path p u 0=p := by simp [path]

lemma from_path (p u : Space n) (i : Fin n) :
    HasDerivAt (fun s => path p u s i) (u i) 0 := by
  simpa [path] using ((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (p i)

def SimpleRoot (f : System n) (r : ℝ) (p : Space n) :=
  ∀ u : Space n, HasDerivAt (fun t => f 0 r (path p u t)) 0 0 → u=0

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
def full (f : E × V → V) (z : E × V) : E × V := (z.1,f z)

lemma full_range {f : E × V → V} {x : E} {p : V}
    (hs : ∀ u : V, HasDerivAt (fun t : ℝ => f (x,p+t • u)) 0 0 → u=0)
    {D : E × V →L[ℝ] E × V} (hd : HasFDerivAt (full f) D (x,p)) :
    LinearMap.range D=⊤ := by
  have hm : (ContinuousLinearMap.fst ℝ E V).comp D = ContinuousLinearMap.fst ℝ E V :=
    hd.fst.unique hasFDerivAt_fst
  have ht (z : E × V) (hz : D z=0) : z=0 := by
    have hh := DFunLike.congr_fun hm z
    change (D z).1=z.1 at hh
    rw [hz] at hh
    obtain ⟨a,u⟩ := z
    have ha : a=0 := hh.symm
    subst a
    have hv : HasDerivAt (fun s : ℝ => p+s • u) u 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
    have he := hd.comp_hasDerivAt_of_eq (0:ℝ)
      ((hasDerivAt_const (0:ℝ) x).prodMk hv) (by simp)
    rw [hz] at he
    have hu : u=0 := hs u he.snd
    rw [hu]
    rfl
  apply LinearMap.range_eq_top.mpr
  apply LinearMap.surjective_of_injective
  intro a b hab
  exact sub_eq_zero.mp (ht (a-b) (by rw [map_sub,show D a=D b from hab,sub_self]))

theorem persist {f : E × V → V} {x : E} {p : V}
    (hd : ContDiff ℝ 1 f) (hp : f (x,p)=0)
    (hs : ∀ u : V, HasDerivAt (fun t : ℝ => f (x,p+t • u)) 0 0 → u=0) :
    ∀ᶠ z : E in 𝓝 x, ∃ u, f (z,u)=0 := by
  have hc : ContDiff ℝ 1 (full f) := contDiff_fst.prodMk hd
  have hh := hc.hasStrictFDerivAt (x:=(x,p)) le_rfl
  have he := hh.map_nhds_eq_of_surj (full_range hs hh.hasFDerivAt)
  have hm : ∀ᶠ v in 𝓝 (full f (x,p)), v ∈ Set.range (full f) := by
    rw [←he,Filter.eventually_map]
    exact Filter.Eventually.of_forall (fun v => ⟨v,rfl⟩)
  have ht : full f (x,p)=(x,0) := by simp [full,hp]
  rw [ht] at hm
  have hn : Continuous (fun t : E => (t,(0:V))) := by fun_prop
  filter_upwards [hn.continuousAt.eventually hm] with z hz
  obtain ⟨⟨a,u⟩,ha⟩ := hz
  have hu := Prod.mk.inj ha
  have h₁ : a=z := hu.1
  subst a
  exact ⟨u,hu.2⟩
end

theorem near_root {f : System n} {r : ℝ} {p : Space n}
    (hd : ContDiff ℝ 1 (fun z : Ambient n => f z.1.1 z.1.2 z.2))
    (hp : f 0 r p=0) (hs : SimpleRoot f r p) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,r), ∃ u, f z.1 z.2 u=0 :=
  persist (x:=(0,r)) (p:=p) hd hp hs

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.persist
#print axioms FHTransfer.Bridge.Deform.PairsLift.near_root
