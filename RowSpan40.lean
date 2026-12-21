module

public import SharpDimension40

@[expose] public section

/-! A generic chart loses at most one row-span dimension. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

abbrev nullTests (a : Square K I) (η : V K) := lineKernel η (Full.space a η)

def columnEval (H : Submodule K (M4 K)) : V K →ₗ[K] H →ₗ[K] V K where
  toFun f := ((mulVecBilin K K).flip f).domRestrict H
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl

def wideRows (a : Square K I) (η f : V K) : Prop :=
  finrank K (columnEval (nullTests a η) f).ker ≤ 1

theorem wideRows_open (a : Square K I) (η : V K) :
    OpenLine K {f | wideRows a η f} := kernel_open _ _

theorem wideRows_live (p : Prepared a η) :
    {f | wideRows a η f}.Nonempty := by
  let H := nullTests a η
  let T := columnEval H
  have mem (i : I) : contraction a η (1 : M4 K) i ∈ Full.space a η := by
    have eq : contraction a η (1 : M4 K) i = Full.gen a η i := by
      apply LinearMap.ext
      intro X
      change a.toCoefficients.physicalContraction η i (X*1) = _
      rw [Matrix.mul_one]
    rw [eq]
    exact Full.member a η i
  have dim : finrank K H < 4 :=
    line_kernel_small a η 1 p.hη p.hreg 1 (Matrix.one_mul _) p.hnz _ mem
  by_contra h
  have big (u : V K) : 2 ≤ finrank K (T u).ker := by
    by_contra! small
    exact h ⟨u,show finrank K (T u).ker ≤ 1 by omega⟩
  have size : 2 ≤ finrank K H := (big 0).trans (Submodule.finrank_le _)
  have small (u : V K) : finrank K (T u).range ≤ 1 := by
    have sz : finrank K (T u).range + finrank K (T u).ker = finrank K H := (T u).finrank_range_add_finrank_ker
    have := big u
    omega
  have free (x : H) (hx : ∀ u, T u x = 0) : x = 0 :=
    Subtype.ext (Full.matrix_ext (fun u => (hx u).trans (zero_mulVec _).symm))
  obtain ⟨L,dl,all⟩ := rank_one_image T size small free
  obtain ⟨x,hx,xn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have xr : x.mulVecLin.range ≤ L := by
    rintro _ ⟨u,rfl⟩
    exact all u ⟨⟨x,hx⟩,rfl⟩
  have low : x.rank ≤ 1 := (Submodule.finrank_mono xr).trans_eq dl
  exact xn (Projection44.no_rank_one a η 1 p.hη 1 (Matrix.one_mul _) p.hnz x low
    (fun i => (lineKernel_iff _ _ x).mp hx _ (mem i)))

theorem chart_kernel (hf : J *ᵥ f = 0) (hR : J * R = 1) (wide : wideRows a η f) :
    finrank K (lineKernel η (restricted a η J)) ≤ 1 := by
  let L := lineKernel η (restricted a η J)
  let H := nullTests a η
  let D := (columnEval H f).ker
  let P := mulRightLinearMap (Fin 4) K J
  have inj : Function.Injective P := by
    intro X Y h
    change X*J = Y*J at h
    have eq := congrArg (fun A => A*R) h
    simpa only [Matrix.mul_assoc,hR,Matrix.mul_one] using eq
  have sub : L.map P ≤ D.map H.subtype := by
    rintro _ ⟨X,hX,rfl⟩
    have mem : X*J ∈ H := by
      apply (lineKernel_iff _ _ _).mpr
      intro q hq
      exact (lineKernel_iff _ _ _).mp hX _ (Submodule.mem_map_of_mem hq)
    refine ⟨⟨X*J,mem⟩,?_,rfl⟩
    change (X*J) *ᵥ f = 0
    rw [← mulVec_mulVec,hf,mulVec_zero]
  have := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (show Function.Injective (P.domRestrict L) from inj.comp L.subtype_injective)] at this
  exact this.trans wide

theorem space_rescale (a : Square K I) (η : V K) (c : I → Kˣ) :
    Full.space (a.rescale c) η = Full.space a η := by
  let k := fun i => ((c i)⁻¹ : Kˣ).val
  have e (i : I) : Full.gen (a.rescale c) η i = k i • Full.gen a η i := by
    apply LinearMap.ext
    intro X
    change a.V i *ᵥ (X *ᵥ ((k i • a.U i) *ᵥ η)) =
      k i • (a.V i *ᵥ (X *ᵥ (a.U i *ᵥ η)))
    rw [smul_mulVec,mulVec_smul,mulVec_smul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Full.gen (a.rescale c) η i.val ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Full.member a η _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change Full.gen a η i.val ∈ _
  apply (Submodule.smul_mem_iff _ (show k i.val ≠ 0 from Units.ne_zero _)).mp
  rw [← e]
  exact Full.member _ _ _

theorem sharp_chart (fr : Frame a η J R) (hf : J *ᵥ f = 0)
    (wide : wideRows a η f) (H : Submodule K (Chart K))
    (into : ∀ C ∈ H, ∀ θ : V K, separableMap matrixTracePairing θ C ∈ restricted a η J) :
    11 + 8 * finrank K H ≤ 3 * finrank K (M3 a η J * B0 a η) := by
  have dim := chart_kernel hf fr.hR wide
  have hX : finrank K (Test K) = 4*3 := by simp [Test,Module.finrank_matrix]
  have hY : finrank K (Chart K) = 4*3 := by simp [Chart,Module.finrank_matrix]
  have h := sharp_dimension 3 hX hY
    (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 4)) matrixTracePairing_injective
    H (restricted a η J) η fr.hη (all_separated a η J R fr.hR) into (by omega)
  have := chart_upper a η J fr.hη
  omega

end
end Length39.Small

#print axioms Length39.Small.wideRows_live
#print axioms Length39.Small.sharp_chart

