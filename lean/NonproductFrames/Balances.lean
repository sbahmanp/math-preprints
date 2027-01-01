import Compatibility
import Witness497

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Obstruction
set_option autoImplicit false
set_option maxHeartbeats 3200000

open FHTransfer.Bridge FHTransfer.Bridge.Deform FHTransfer.Bridge.Deform.PairsLift
open Skew

def balances (m n : ℝ) (p : Point) : Fin 4 → ℝ :=
  let x := p 0
  let y := p 1
  let z := p 2
  let t := p 3
  let a := p 4
  let b := p 5
  let c := p 6
  let d := p 7
  let g := (m-2)*a^2-b^2
  let l := (n-2)*c^2-d^2
  ![(n-2)*z^2-t^2+(m-1)*((a^2+b^2)*l+2*c*(x*a+y*b)),
    (m-2)*x^2-y^2+(n-1)*((c^2+d^2)*g+2*a*(z*c+t*d)),
    2*x*z+g*l+2*c*((m-2)*x*a-y*b)+2*a*((n-2)*z*c-t*d),
    y*t+2*a*b*c*d-d*(x*b+y*a)-b*(z*d+t*c)]

def table (r : ℝ) (u : Fin 4 → ℝ) : Grid := ((r,2*u 0,0),(2*u 1,2*u 2,0),(0,0,4*u 3))

lemma expand_balances (m n : ℝ) {p : Point} (hp : UnitPairs p) :
    energy m n p=table (2*m*n-1) (balances m n p) := by
  have he := diagonal m n hp
  apply Prod.ext
  · apply Prod.ext
    · exact he
    apply Prod.ext
    all_goals (simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,balances,table]; ring)
  apply Prod.ext <;> apply Prod.ext
  all_goals try apply Prod.ext
  all_goals (simp [energy,sqSum,gridMul,trio,mult,gridA,gridB,gridD,balances,table]; ring)

lemma balances_suffice {m n : ℝ} {p : Point} (hp : UnitPairs p) (h : balances m n p=0) :
    energy m n p=baseGrid (2*m*n-1) := by
  rw [expand_balances _ _ hp,h]
  simp [baseGrid,table]

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma tile_identifies {K : Kernel F} {L : Kernel G} (hk : alternating K.p)
    [Nontrivial F] [Nontrivial G] {r : ℝ} {u : Fin 4 → ℝ}
    (h : tile K L (table r u)=tile K L (baseGrid r)) : u=0 := by
  obtain ⟨x,hx⟩ := exists_ne (0:F)
  obtain ⟨y,hy⟩ := exists_ne (0:G)
  have h0 := congrFun h (0,y)
  have h1 := congrFun h (x,0)
  rw [second_value K L _ hy,second_value K L _ hy] at h0
  rw [first_value K L _ hx,first_value K L _ hx] at h1
  simp [table,baseGrid] at h0 h1
  have h2 := congrFun h (x,y)
  have h3 := congrFun h (-x,y)
  rw [outer_value K L _ hx hy,outer_value K L _ hx hy] at h2
  rw [outer_value K L _ (neg_ne_zero.mpr hx) hy,outer_value K L _ (neg_ne_zero.mpr hx) hy,
    hk x] at h3
  simp [table,baseGrid] at h2 h3
  have w : (u 2:ℂ)=0 := by linear_combination (h2+h3)/4
  have hk0 : K.p x≠0 := by intro he; have := K.unit x hx; simp [he] at this
  have hl0 : L.p y≠0 := by intro he; have := L.unit y hy; simp [he] at this
  have v : (u 3:ℂ)*K.p x*L.p y=0 := by linear_combination (h2-h3)/8
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_right hl0)).resolve_right hk0
  simp only [Complex.ofReal_eq_zero] at w z
  funext i
  fin_cases i <;> simp [h0,h1,w,z]

end FHTransfer.Obstruction
#print axioms FHTransfer.Obstruction.expand_balances
#print axioms FHTransfer.Obstruction.balances_suffice
#print axioms FHTransfer.Obstruction.tile_identifies
