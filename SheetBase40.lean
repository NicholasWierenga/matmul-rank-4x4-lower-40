module

public import TwoReduction40

@[expose] public section

/-! The full inverse image of a chart is intrinsic to its normal.
It is preserved by every derivation fixing this normal and the data. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

abbrev raw (a : Square K I) (η f : V K) :=
  conductorPhysicalSpace a.toCoefficients.gamma (dirs a η f)

abbrev fibres {ι : Type*} (v : ι → K) : Submodule K (Matrix ι (Fin 4) K) :=
  (vecMulVecBilin K K v).range

abbrev sheet (a : Square K I) (η f : V K) :=
  raw a η f ⊔ fibres f

theorem mem_fibres {ι : Type*} {v : ι → K} {A : Matrix ι (Fin 4) K} :
    A ∈ fibres v ↔ ∃ x : V K, vecMulVec v x = A := Iff.rfl

theorem raw_scale (a : Square K I) (η f : V K) (c : I → Kˣ) :
    raw (a.rescale c) η f = raw a η f := by
  let M := dirs a η f
  let N := a.toCoefficients.gamma.range
  have me : dirs (a.rescale c) η f = M.map (coordinateScale c).symm.toLinearMap := by
    rw [dirs,show M = (coordinateHyperplane f).map (words a η) from rfl,← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    change (a.toCoefficients.rescale c).alpha (vecMulVec η x) = _
    rw [Coefficients.alpha_rescale]
    rfl
  have ne : (a.rescale c).toCoefficients.gamma.range = N.map (coordinateScale c).toLinearMap :=
    a.toCoefficients.range_gamma_rescale c
  have first : conductor (a.rescale c).toCoefficients.gamma.range (dirs (a.rescale c) η f) =
      (conductor N M).map (twoScales c).toLinearMap := by
    ext w
    obtain ⟨x,rfl⟩ := (twoScales c).surjective w
    rw [me,ne,mem_conductor]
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
  have prod : dirs (a.rescale c) η f * conductor (a.rescale c).toCoefficients.gamma.range
      (dirs (a.rescale c) η f) = (M * conductor N M).map (coordinateScale c).toLinearMap := by
    rw [first,me]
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
  have ge : (a.rescale c).toCoefficients.gamma =
      (coordinateScale c).toLinearMap.comp a.toCoefficients.gamma := a.toCoefficients.gamma_rescale c
  ext C
  change (a.rescale c).toCoefficients.gamma C ∈ dirs (a.rescale c) η f *
      conductor (a.rescale c).toCoefficients.gamma.range (dirs (a.rescale c) η f) ↔
    a.toCoefficients.gamma C ∈ M * conductor N M
  rw [prod,ge,LinearMap.comp_apply]
  exact ⟨fun ⟨y,hy,h⟩ => (coordinateScale c).injective h ▸ hy,
    fun h => ⟨_,h,rfl⟩⟩

theorem raw_chart (G : Low (a.rescale c) η J R f) :
    raw a η f = physical (a.rescale c) η J := by
  rw [← raw_scale a η f c,raw,dirs,← chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf,← LinearMap.range_comp]
  rfl

abbrev left (J : Chart K) := mulLeftLinearMap (Fin 4) K J

theorem ker_left (h : J.mulVecLin.ker = Submodule.span K {f}) :
    (left J).ker = fibres f := by
  ext A
  rw [LinearMap.mem_ker,mem_fibres]
  change J*A = 0 ↔ _
  constructor
  · intro killed
    have all (j : Fin 4) : A.col j ∈ Submodule.span K {f} := by
      rw [← h,LinearMap.mem_ker,mulVecLin_apply]
      funext i
      exact congrArg (fun X => X i j) killed
    choose x hx using fun j => Submodule.mem_span_singleton.mp (all j)
    refine ⟨x,?_⟩
    ext i j
    rw [vecMulVec_apply,mul_comm]
    exact congrFun (hx j) i
  rintro ⟨x,rfl⟩
  have hf : J *ᵥ f = 0 := LinearMap.mem_ker.mp (h.ge (Submodule.mem_span_singleton_self _))
  rw [mul_vecMulVec,hf,zero_vecMulVec]

theorem sheet_eq (G : Low (a.rescale c) η J R f) :
    sheet a η f = (projected (a.rescale c) η J).comap (left J) := by
  rw [sheet,raw_chart G,← ker_left G.ker,projected,Submodule.comap_map_eq]

theorem project_sheet (G : Low (a.rescale c) η J R f) :
    (sheet a η f).map (left J) = projected (a.rescale c) η J := by
  rw [sheet_eq G,Submodule.map_comap_eq]
  apply inf_eq_right.mpr
  rintro _ ⟨X,_,rfl⟩
  exact ⟨X,rfl⟩

omit [Fintype I] in
theorem dim_fibres {ι : Type*} [Fintype ι] {v : ι → K} (vn : v ≠ 0) :
    finrank K (fibres v) = 4 := by
  have inj : Function.Injective (vecMulVecBilin K K v : V K →ₗ[K] Matrix ι (Fin 4) K) := by
    obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ vn
    intro x y h
    have e := congrArg (fun X => t ᵥ* X) (show vecMulVec v x = vecMulVec v y from h)
    simpa only [vecMul_vecMulVec,ht,one_smul] using e
  rw [fibres,LinearMap.finrank_range_of_inj inj]
  simp

theorem dim_sheet (G : Low (a.rescale c) η J R f) : finrank K (sheet a η f) = 9 := by
  have h := count_kernel (left J) (sheet a η f)
  rw [project_sheet G,ker_left G.ker,inf_eq_right.mpr (show fibres f ≤ sheet a η f from le_sup_right),
    dim_fibres G.fn,G.five] at h
  exact h.symm

end Glue
end
end Length39.Small



