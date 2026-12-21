module

public import FirstRegular344

@[expose] public section

/-! The full second conductor injects into maps from the response
span to the column hyperplane. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

abbrev F (η : V K) := coordinateHyperplane η

theorem row_target (z : Z a η) (v : planeValues a η) :
    v.val z ∈ coordinateHyperplane η := by
  have sub : planeValues a η ≤ (coordinateHyperplane η).comap (LinearMap.applyₗ z) := by
    apply iSup_le
    intro u
    rintro _ ⟨x,rfl⟩
    change x ᵥ* realize a η z u ∈ coordinateHyperplane η
    exact (mem_matricesInto _ _).mp (realize_mem a η z u) ⟨x,rfl⟩
  exact sub v.property

abbrev Target (a : Rect K I) (η : V K) := planeValues a η →ₗ[K] coordinateHyperplane η

def encode (a : Rect K I) (η : V K) : Z a η →ₗ[K] Target a η where
  toFun z := ((LinearMap.applyₗ z).domRestrict (planeValues a η)).codRestrict _ (row_target z)
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro x
    exact Subtype.ext (map_add x.val z w)
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro x
    exact Subtype.ext (map_smul x.val c z)

theorem encode_value (z : Z a η) (u : Three K) (x : V K) :
    (encode a η z (normalizedRead a η u x)).val = x ᵥ* realize a η z u := rfl

theorem encode_inj (n : Normal a η) : Function.Injective (encode a η) := by
  intro z w h
  obtain ⟨v,vn⟩ := exists_ne (0 : Three K)
  have zero : realize a η z v = realize a η w v := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (DFunLike.congr_fun h (normalizedRead a η v x))
  apply Eighteen.multiply_inj n v vn
  change rectWord a η v * z.val = rectWord a η v * w.val
  rw [← beta_realize,← beta_realize,zero]

theorem target_size (hη : η ≠ 0) :
    finrank K (Target a η) = finrank K (planeValues a η) * 3 := by
  have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η hη;omega
  unfold Target
  rw [Module.finrank_linearMap,hf]

theorem two_low (n : Normal a η) (hz : 4 ≤ finrank K (Z a η)) :
    2 ≤ finrank K (planeValues a η) := by
  have le := LinearMap.finrank_le_finrank_of_injective (encode_inj n)
  rw [target_size n.nonzero] at le
  omega

theorem normalized_kernel (v : Three K) :
    (normalizedRead a η v).ker = (response a η v).ker := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end
end Rect33.Low

#print axioms Rect33.Low.two_low

