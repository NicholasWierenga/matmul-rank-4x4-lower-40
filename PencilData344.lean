module

public import LowPlane344

@[expose] public section

/-! Physical decoding of a column pencil. Each response map in
the pencil is injective on the three-space. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _


abbrev Column (a : Rect K I) (η : V K) := Module.Dual K (planeValues a η)

structure Pencil (a : Rect K I) (η : V K) : Prop where
  n : Normal a η
  dim : finrank K (planeValues a η) = 2
  onto : ∀ v, v ≠ 0 → Function.Surjective (normalizedRead a η v)

theorem pencil [IsAlgClosed K] (n : Normal a η) (hz : 5 ≤ finrank K (Z a η))
    (he : 5 ≤ finrank K (E a η)) : Pencil a η := by
  have d := two_columns n hz he
  refine ⟨n,d,?_⟩
  intro v vn
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have q := (normalizedRead a η v).finrank_range_add_finrank_ker
  have eq : finrank K (normalizedRead a η v).ker = 2 := by
    rw [normalized_kernel,response_kernel]
    exact every_two n hz he v vn
  rw [eq,show finrank K (V K) = 4 by simp [V]] at q
  omega

def arrow (f : Column a η) : Three K →ₗ[K] V K :=
  (dotProductEquiv K (Fin 4)).symm.toLinearMap.comp
    ((f.compRight K).comp (normalizedRead a η))

theorem arrow_val (f : Column a η) (u : Three K) (x : V K) :
    x ⬝ᵥ arrow f u = f (normalizedRead a η u x) := by
  rw [dotProduct_comm]
  exact DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply
    (f.comp (normalizedRead a η u))) x

theorem arrow_inj (p : Pencil a η) (f : Column a η) (fn : f ≠ 0) :
    Function.Injective (arrow f) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u h
  by_contra un
  apply fn
  apply LinearMap.ext
  intro w
  obtain ⟨x,rfl⟩ := p.onto u un w
  rw [← arrow_val,h,dotProduct_zero]
  rfl

def decode (a : Rect K I) (η : V K) (u : Three K) :
    Target a η →ₗ[K] M4 K where
  toFun L := rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp
    (L.comp (normalizedRead a η u)))
  map_add' := by
    intro L R
    rw [LinearMap.add_comp,LinearMap.comp_add,map_add]
  map_smul' := by
    intro c L
    rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul]
    rfl

theorem decode_row (u : Three K) (L : Target a η) (x : V K) :
    x ᵥ* decode a η u L = (L (normalizedRead a η u x)).val := by
  have e := rowLinearEquiv.apply_symm_apply
    ((coordinateHyperplane η).subtype.comp (L.comp (normalizedRead a η u)))
  rw [rowLinearEquiv_apply] at e
  exact DFunLike.congr_fun e x

theorem decode_encode (u : Three K) (z : Z a η) :
    decode a η u (encode a η z) = realize a η z u := by
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
  apply LinearMap.ext
  intro x
  exact (decode_row u _ x).trans (encode_value z u x)

theorem decode_pure (u : Three K) (f : Column a η) (g : coordinateHyperplane η) :
    decode a η u (f.smulRight g) = vecMulVec (arrow f u) g.val := by
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
  apply LinearMap.ext
  intro x
  rw [vecMulLinear_apply,vecMulLinear_apply,decode_row,vecMul_vecMulVec,arrow_val]
  rfl

def readAt (a : Rect K I) (η : V K) (i : I) (u : Three K) :
    Module.Dual K (Target a η) :=
  (LinearMap.proj i).comp (a.toCoefficients.beta.comp (decode a η u))

theorem read_kills (i : I) (u : Three K) (zero : rectWord a η u i = 0) :
    (encode a η).range ≤ (readAt a η i u).ker := by
  rintro _ ⟨z,rfl⟩
  change a.toCoefficients.beta (decode a η u (encode a η z)) i = 0
  rw [decode_encode,beta_realize,Pi.mul_apply,zero,zero_mul]

theorem read_pure (i : I) (u : Three K) (f : Column a η) (g : coordinateHyperplane η) :
    readAt a η i u (f.smulRight g) = g.val ⬝ᵥ (a.V i *ᵥ arrow f u) := by
  change trace (a.V i * decode a η u (f.smulRight g)) = _
  rw [decode_pure,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

end
end Rect33.Low

#print axioms Rect33.Low.pencil
#print axioms Rect33.Low.read_pure

