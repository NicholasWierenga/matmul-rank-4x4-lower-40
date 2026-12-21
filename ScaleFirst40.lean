module

public import FirstProduct40

@[expose] public section

/-! Compensated rescaling of labels acts by a square on the first
conductor and leaves its physical realization unchanged. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (c : I → Kˣ)

abbrev twoScales (c : I → Kˣ) := (coordinateScale c).trans (coordinateScale c)

omit [Fintype I] in
theorem scaled_mul (m x : I → K) :
    (coordinateScale c).symm m * twoScales c x = coordinateScale c (m*x) := by
  funext i
  change (((c i)⁻¹ : Kˣ).val*m i) * ((c i).val*((c i).val*x i)) =
    (c i).val*(m i*x i)
  rw [mul_mul_mul_comm]
  simp [mul_left_comm]

theorem first_scale :
    Rank344.D (a.rescale c) η = (Rank344.D a η).map (twoScales c).toLinearMap := by
  let M := Rank344.M a η
  let N := a.toCoefficients.gamma.range
  have me : Rank344.M (a.rescale c) η = M.map (coordinateScale c).symm.toLinearMap :=
    a.toCoefficients.alphaOn_rescale c (coordinateHyperplane η)
  have ne : (a.rescale c).toCoefficients.gamma.range = N.map (coordinateScale c).toLinearMap :=
    a.toCoefficients.range_gamma_rescale c
  ext w
  obtain ⟨x,rfl⟩ := (twoScales c).surjective w
  rw [Rank344.D,me,ne,mem_conductor]
  constructor
  · intro h
    refine ⟨x,mem_conductor.mpr ?_,rfl⟩
    intro m hm
    obtain ⟨y,hy,e⟩ := h ((coordinateScale c).symm m) ⟨m,hm,rfl⟩
    rw [scaled_mul] at e
    exact (coordinateScale c).injective e ▸ hy
  · rintro ⟨y,hy,e⟩ _ ⟨m,hm,rfl⟩
    have yx : y = x := (twoScales c).injective e
    subst y
    exact ⟨m*x,mem_conductor.mp hy _ hm,(scaled_mul c m x).symm⟩

theorem first_dim_scale :
    finrank K (Rank344.D (a.rescale c) η) = finrank K (Rank344.D a η) := by
  rw [first_scale,LinearEquiv.finrank_map_eq]

theorem star_scale :
    Rank344.E (a.rescale c) η = (Rank344.E a η).map (coordinateScale c).toLinearMap := by
  have me : Rank344.M (a.rescale c) η =
      (Rank344.M a η).map (coordinateScale c).symm.toLinearMap :=
    a.toCoefficients.alphaOn_rescale c (coordinateHyperplane η)
  rw [Rank344.E,me,first_scale]
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨m,hm,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨m*x,Submodule.mul_mem_mul hm hx,(scaled_mul c m x).symm⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  intro m hm x hx
  rw [Submodule.mem_comap]
  change coordinateScale c (m*x) ∈ _
  rw [← scaled_mul]
  exact Submodule.mul_mem_mul ⟨m,hm,rfl⟩ ⟨x,hx,rfl⟩

theorem phys_scale : Rank344.Phys (a.rescale c) η = Rank344.Phys a η := by
  have ge : (a.rescale c).toCoefficients.gamma =
      (coordinateScale c).toLinearMap.comp a.toCoefficients.gamma :=
    a.toCoefficients.gamma_rescale c
  ext C
  change (a.rescale c).toCoefficients.gamma C ∈ Rank344.E (a.rescale c) η ↔
    a.toCoefficients.gamma C ∈ Rank344.E a η
  rw [ge,LinearMap.comp_apply,star_scale]
  exact ⟨fun ⟨y,hy,h⟩ => (coordinateScale c).injective h ▸ hy,
    fun h => ⟨_,h,rfl⟩⟩

end
end Length39.Small

#print axioms Length39.Small.phys_scale

