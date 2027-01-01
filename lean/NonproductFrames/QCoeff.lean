import FieldKernels

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Tri (V : Type) := V × V × V
abbrev Grid := Tri (Tri ℝ)

/-- Structure constants in the basis delta, punctured constant and signed core. -/
def mult {V W : Type} [AddCommGroup W] [Module ℝ W]
    (m : ℝ) (op : V → V → W) (a b : Tri V) : Tri W :=
  (op a.1 b.1 + (m-1) • (op a.2.1 b.2.1 + op a.2.2 b.2.2),
   op a.1 b.2.1 + op a.2.1 b.1 + (m-2) • op a.2.1 b.2.1 - op a.2.2 b.2.2,
   op a.1 b.2.2 + op a.2.2 b.1 - op a.2.1 b.2.2 - op a.2.2 b.2.1)

def trio (n : ℝ) := mult n (fun a b : ℝ => a*b)
def gridMul (m n : ℝ) := mult m (trio n)
def baseGrid (x : ℝ) : Grid := ((x,0,0),(0,0,0),(0,0,0))
def sqSum (m n : ℝ) (a b c : Grid) := gridMul m n a a + gridMul m n b b + gridMul m n c c

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
 (K : Kernel G)

def series (a : Tri ℝ) :=
  (a.1:ℂ) • delta G + (a.2.1:ℂ) • rest G + (a.2.2:ℂ) • K.p

lemma series_star (a : Tri ℝ) : reflected (series K a)=series K a := by
  simp only [series,refl_add,refl_smul,Complex.conj_ofReal,refl_d,refl_rest,K.adj]

lemma series_add (a b : Tri ℝ) : series K (a+b)=series K a+series K b := by
  simp only [series,Prod.fst_add,Prod.snd_add,Complex.ofReal_add]
  module

lemma series_sub (a b : Tri ℝ) : series K (a-b)=series K a-series K b := by
  simp only [series,Prod.fst_sub,Prod.snd_sub,Complex.ofReal_sub]
  module

lemma series_scale (x : ℝ) (a : Tri ℝ) : series K (x • a)=x • series K a := by
  funext i
  simp [series,Complex.real_smul]
  ring

lemma series_prod (a b : Tri ℝ) :
    series K (trio (Fintype.card G) a b)=convolve (series K a) (series K b) := by
  simp only [series,trio,mult,smul_eq_mul,add_conv,conv_add,smul_conv,conv_smul,
    d_conv,conv_d,rest_conv_rest,K.rest_core,K.conv_rest,K.square_alt]
  push_cast
  module

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.series_star
#print axioms FHTransfer.Bridge.Deform.PairsLift.series_add
#print axioms FHTransfer.Bridge.Deform.PairsLift.series_prod
#print axioms FHTransfer.Bridge.Deform.PairsLift.series_sub
#print axioms FHTransfer.Bridge.Deform.PairsLift.series_scale
