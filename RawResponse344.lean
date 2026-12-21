module

public import PlaneCode344
public import NoFive344

@[expose] public section

/-! A second column removes at most four conductor dimensions when
the response span has dimension four. This statement survives rescaling. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

def readColumn : Z a η →ₗ[K] Module.Dual K (planeValues a η) where
  toFun z :=
    { toFun := fun X => X.val z ⬝ᵥ θ
      map_add' := by
        intro X Y
        rw [Submodule.coe_add,LinearMap.add_apply,add_dotProduct]
      map_smul' := by
        intro c X
        rw [Submodule.coe_smul,LinearMap.smul_apply,smul_dotProduct];rfl }
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro X
    change X.val (z+w) ⬝ᵥ θ = X.val z ⬝ᵥ θ + X.val w ⬝ᵥ θ
    rw [map_add,add_dotProduct]
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro X
    change X.val (c • z) ⬝ᵥ θ = c • (X.val z ⬝ᵥ θ)
    rw [map_smul,smul_dotProduct]

theorem column_quiet (z : Z a η) (h : readColumn a η θ z = 0) :
    z.val ∈ quiet a η θ := by
  apply mem_conductor.mpr
  rintro _ ⟨v,rfl⟩
  refine ⟨mem_conductor.mp z.property _ ⟨_,(hyperplaneInput η v).property,rfl⟩,?_⟩
  rw [← beta_realize]
  apply (beta_kills a θ (realize a η z v)).mpr
  funext i
  let x : V K := Pi.single i 1
  have y : (x ᵥ* realize a η z v) ⬝ᵥ θ = 0 := DFunLike.congr_fun h (normalizedRead a η v x)
  rw [← dotProduct_mulVec] at y
  simpa [x] using y

theorem quiet_size (z : 8 ≤ finrank K (Z a η))
    (four : finrank K (planeValues a η) = 4) : 4 ≤ finrank K (quiet a η θ) := by
  let f := readColumn a η θ
  have cap := f.range.finrank_le
  change finrank K f.range ≤ finrank K (planeValues a η →ₗ[K] K) at cap
  rw [Module.finrank_linearMap,four,finrank_self,mul_one] at cap
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=Z a η)
    (V₂:=Module.Dual K (planeValues a η)) f
  have sub : f.ker.map (Z a η).subtype ≤ quiet a η θ := by
    rintro _ ⟨w,hw,rfl⟩
    exact column_quiet a η θ w hw
  have lo := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at lo
  omega

theorem word_scale (c : I → Kˣ) (v : Three K) (i : I) :
    rectWord (a.rescale c) η v i = ((c i)⁻¹ : Kˣ).val * rectWord a η v i := by
  rw [rectWord_value,rectWord_value]
  change v ⬝ᵥ ((((c i)⁻¹ : Kˣ).val • a.U i) *ᵥ η) = _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem undo_quiet (c : I → Kˣ) :
    finrank K (quiet (a.rescale c) η θ) ≤ finrank K (quiet a η θ) := by
  let E := coordinateScale c⁻¹
  have sub : (quiet (a.rescale c) η θ).map E.toLinearMap ≤ quiet a η θ := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_conductor.mpr
    rintro _ ⟨v,rfl⟩
    have h := mem_conductor.mp hz _ ⟨v,rfl⟩
    have eq : rectWord a η v * E.toLinearMap z = rectWord (a.rescale c) η v * z := by
      funext i
      rw [Pi.mul_apply,Pi.mul_apply,word_scale]
      change rectWord a η v i * (((c i)⁻¹ : Kˣ).val * z i) = _
      ring
    rw [eq]
    exact h
  have lo := Submodule.finrank_mono sub
  rwa [LinearEquiv.finrank_map_eq] at lo

theorem dual_scale (c : I → Kˣ) :
    dualTest (a.rescale c) η = dualTest a η := by
  apply LinearMap.ext
  intro w
  have eq : w = ∑ i, w i • Pi.single i 1 := by
    funext i
    simp [Pi.single_apply]
  rw [eq,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  congr 1
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  rw [generator,generator,label_eval,label_eval,word_scale]
  change (((c i)⁻¹ : Kˣ).val * rectWord a η v i) • (x ᵥ* ((c i).val • a.W i)) = _
  rw [vecMul_smul,smul_smul,mul_comm _ (rectWord a η v i),mul_assoc,
    Units.inv_mul,mul_one]
  rfl

end
end Rect33.Two

#print axioms Rect33.Two.quiet_size
#print axioms Rect33.Two.undo_quiet
#print axioms Rect33.Two.dual_scale

