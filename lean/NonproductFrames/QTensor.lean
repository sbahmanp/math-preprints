import QCoeff

open Matrix Complex Filter Topology
open scoped BigOperators Matrix ComplexConjugate Kronecker ContDiff
noncomputable section
namespace FHTransfer.Bridge.Deform.PairsLift
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F G : Type} [AddCommGroup F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq F] [DecidableEq G] in
lemma tensor_conv (a f : F → ℂ) (b g : G → ℂ) :
    convolve (tensor a b) (tensor f g)=tensor (convolve a f) (convolve b g) := by
  funext x
  change ∑ y : F × G,(a (x.1-y.1)*b (x.2-y.2))*(f y.1*g y.2)=
    (∑ i,a (x.1-i)*f i)*(∑ j,b (x.2-j)*g j)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => mul_mul_mul_comm _ _ _ _)

omit [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G] in
lemma tensor_refl (a : F → ℂ) (b : G → ℂ) :
    reflected (tensor a b)=tensor (reflected a) (reflected b) := by
  funext i
  simp [reflected,tensor]

omit [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G] in
lemma tensor_sub (a a' : F → ℂ) (b : G → ℂ) :
    tensor (a-a') b=tensor a b-tensor a' b := by funext i; simp [tensor,sub_mul]

omit [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G] in
lemma sub_tensor (a : F → ℂ) (b b' : G → ℂ) :
    tensor a (b-b')=tensor a b-tensor a b' := by funext i; simp [tensor,mul_sub]

omit [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G] in
lemma neg_tensor (a : F → ℂ) (b : G → ℂ) :
    tensor (-a) b= -tensor a b := by funext i; simp [tensor]

omit [AddCommGroup F] [AddCommGroup G] [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G] in
lemma real_tensor (x : ℝ) (a : F → ℂ) (b : G → ℂ) :
    tensor a (x • b)=(x:ℂ) • tensor a b := by
  funext i
  simp only [tensor,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  ring

variable (K : Kernel F) (L : Kernel G)

def tile (p : Grid) :=
  tensor (delta F) (series L p.1) +
  tensor (rest F) (series L p.2.1) +
  tensor K.p (series L p.2.2)

lemma tile_star (p : Grid) : reflected (tile K L p)=tile K L p := by
  simp only [tile,refl_add,tensor_refl,refl_d,refl_rest,K.adj,series_star]

lemma tile_add (p q : Grid) : tile K L (p+q)=tile K L p+tile K L q := by
  simp only [tile,Prod.fst_add,Prod.snd_add,series_add,add_tensor]
  abel

lemma tile_prod (p q : Grid) :
    tile K L (gridMul (Fintype.card F) (Fintype.card G) p q)=
      convolve (tile K L p) (tile K L q) := by
  simp only [tile,gridMul,mult,series_add,series_sub,series_scale,series_prod,
    add_conv,conv_add,tensor_conv,d_conv,conv_d,rest_conv_rest,K.rest_core,K.conv_rest,K.square_alt,
    tensor_add,add_tensor,tensor_smul,real_tensor,tensor_sub,sub_tensor,neg_tensor]
  push_cast
  module

lemma tile_base (x : ℝ) : tile K L (baseGrid x)=(x:ℂ) • delta (F × G) := by
  funext i
  by_cases hi : i.1=0 <;> by_cases hj : i.2=0 <;>
    simp [tile,baseGrid,series,tensor,delta,Prod.ext_iff,hi,hj]

end FHTransfer.Bridge.Deform.PairsLift
#print axioms FHTransfer.Bridge.Deform.PairsLift.tensor_conv
#print axioms FHTransfer.Bridge.Deform.PairsLift.tile_add
#print axioms FHTransfer.Bridge.Deform.PairsLift.tile_prod
#print axioms FHTransfer.Bridge.Deform.PairsLift.tile_base
#print axioms FHTransfer.Bridge.Deform.PairsLift.tensor_refl
#print axioms FHTransfer.Bridge.Deform.PairsLift.tensor_sub
#print axioms FHTransfer.Bridge.Deform.PairsLift.sub_tensor
#print axioms FHTransfer.Bridge.Deform.PairsLift.neg_tensor
#print axioms FHTransfer.Bridge.Deform.PairsLift.real_tensor
#print axioms FHTransfer.Bridge.Deform.PairsLift.tile_star
