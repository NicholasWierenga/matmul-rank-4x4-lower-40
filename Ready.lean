module

public import ExtremalSecond
public import Robust

@[expose] public section

/-! Simultaneous normalization and projection with robust point tests. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev secondCols (G : Set I) : Submodule K (V K) :=
  ⨆ i : G, (a.V i.val).mulVecLin.range

abbrev thirdRows (G : Set I) :=
  matrixColumnCore (Submodule.span K ((fun i => (a.W i).transpose) '' G))

structure Ready (a : Square K I) (η : V K) (J : Chart K) (R : Test K) (f : V K) : Prop where
  core : Frame a η J R
  nonzero : a.toCoefficients.NonzeroTerms
  hdir : MatrixDirectionGeneric a.U η
  hf : J *ᵥ f = 0
  hw : ∀ i, a.W i *ᵥ f ≠ 0
  av : ∀ G, η ∈ secondCols a G → secondCols a G = ⊤
  aw : ∀ G, f ∈ coordinateOrthogonal (thirdRows a G) → thirdRows a G = ⊥
  test : safe (pts a η) J

theorem full_preparation [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ b : Square K I, ∃ θ, Prepared b θ ∧
      ∀ G, θ ∈ secondCols b G → secondCols b G = ⊤ := by
  classical
  let Vspaces := Sum.elim (fun i => (a.V i).mulVecLin.range) (secondCols a)
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) Vspaces
  obtain ⟨q,hq,hd⟩ := direction_open a.U
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f*q) (fun _ => mul_ne_zero hf hq)
  obtain ⟨θ,hθg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hθ,hgen,ha,hb,hfull,he⟩ := hcol θ (hθg ())
  have hfg := he ()
  rw [map_mul,mul_ne_zero_iff] at hfg
  have hall (i) (hi : θ ∈ Vspaces i) : Vspaces i = ⊤ := by
    apply top_unique
    intro x _
    simpa only [one_mulVec] using good θ hfg.1 i () (by simpa only [one_mulVec] using hi) x
  have hreg : regular a θ := by
    intro i hi
    exact LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp
      (hall (Sum.inl i) hi))
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn θ hθ hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let c := fun i => ((u i)⁻¹ : Kˣ).val
  have hc : ∀ i, c i ≠ 0 := fun i => Units.ne_zero _
  exact ⟨a.rescale u,θ,⟨hθ,(matrixColumnGeneric_smul_iff a.U c hc θ).mpr hgen,hreg,
    core.nonzero_terms,h1,hnz,direction_scale a.U θ (hd θ hfg.2) c hc⟩,
    fun G => hall (Sum.inr G)⟩

theorem rows_rescale (c : I → Kˣ) (G : Set I) :
    thirdRows (a.rescale c) G = thirdRows a G := by
  have eq : (fun i => ((a.rescale c).W i).transpose) =
      (fun i => (c i).val • (a.W i).transpose) := by
    funext i
    change ((c i).val • a.W i).transpose = _
    rw [transpose_smul]
  rw [thirdRows,eq,span_image_smul_eq (fun i => (a.W i).transpose)
    (fun i => (c i).val) (fun _ => Units.ne_zero _) G]

theorem assemble [Infinite K] (prep : Prepared a η)
    (av : ∀ G, η ∈ secondCols a G → secondCols a G = ⊤) :
    ∃ b : Square K I, ∃ B R f, Ready b η B R f := by
  classical
  let T := Sum.elim (Sum.elim (evaluated a η) (groupCore a))
    (Sum.elim (fun i => (a.W i).mulVecLin.ker)
      (fun G => coordinateOrthogonal (thirdRows a G)))
  obtain ⟨f,hf0,away,tests⟩ := all_centers T (pts a η)
  obtain ⟨B,R,hR,hker,_⟩ := chart_of_line f hf0
  have hf : B *ᵥ f = 0 := LinearMap.mem_ker.mp (show f ∈ B.mulVecLin.ker by
    rw [hker]; exact Submodule.subset_span (Set.mem_singleton _))
  have hg : Generic a η B := fun G h => avoids B f hker _ (away (Sum.inl (Sum.inl G)) h)
  have hs : strong a B := fun G h => avoids B f hker _ (away (Sum.inl (Sum.inr G)) h)
  have hw (i) : a.W i *ᵥ f ≠ 0 := by
    apply away (Sum.inr (Sum.inl i))
    intro h
    have hz : (a.W i).mulVecLin = 0 := LinearMap.ker_eq_top.mp h
    apply (prep.hn i).2.2
    ext r s
    simpa [mulVecLin_apply] using congrFun (DFunLike.congr_fun hz (Pi.single s 1)) r
  obtain ⟨u,hu⟩ := nonzero_words a η B prep.hη prep.h1 hg
  let c : I → Kˣ := fun i => Units.mk0 _ (hu i)
  let k := fun i => ((c i)⁻¹ : Kˣ).val
  have hk : ∀ i, k i ≠ 0 := fun _ => Units.ne_zero _
  have fr : Frame (a.rescale c) η B R := by
    refine ⟨prep.hη,(matrixColumnGeneric_smul_iff a.U k hk η).mpr prep.hgen,
      prep.hreg,(fun i => (prep.hn i).2.1),hR,?_,?_,?_,?_⟩
    · intro G
      rw [eval_rescale]
      exact hg G
    · intro G
      rw [core_rescale]
      exact hs G
    · refine ⟨u,?_⟩
      funext i
      change (a.toCoefficients.rescale c).alpha (vecMulVec η (u ᵥ* B)) i = 1
      rw [Coefficients.alpha_rescale]
      change ((c i)⁻¹ : Kˣ).val * (c i).val = 1
      simp
    · have he : Rank344.M (a.rescale c) η =
          (Rank344.M a η).map (coordinateScale (fun i => (c i)⁻¹)).toLinearMap :=
        a.toCoefficients.alphaOn_rescale c _
      rw [he]
      exact (coordinateScale_no_zero_divisors_iff _ _ _).mpr prep.hnz
  refine ⟨a.rescale c,B,R,f,fr,a.nonzeroTerms_rescale c prep.hn,
    direction_scale a.U η prep.hdir k hk,hf,?_,av,?_,?_⟩
  · intro i
    change ((c i).val • a.W i) *ᵥ f ≠ 0
    rw [smul_mulVec]
    exact smul_ne_zero (Units.ne_zero _) (hw i)
  · intro G
    rw [rows_rescale]
    intro hm
    have ht : coordinateOrthogonal (thirdRows a G) = ⊤ :=
      by_contra (fun h => away (Sum.inr (Sum.inr G)) h hm)
    have dim := finrank_coordinateOrthogonal (thirdRows a G)
    rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
    exact Submodule.finrank_eq_zero.mp (by omega)
  · have he (i) : pts (a.rescale c) η i = k i • pts a η i := smul_mulVec _ _ _
    intro G hit
    have old : overlap (fun i : G => pts a η i.val) := by
      intro φ ψ hφ hψ
      obtain ⟨i,hi,hj⟩ := hit φ ψ hφ hψ
      simp only [he,map_smul] at hi hj
      refine ⟨i,?_,?_⟩
      · change φ (pts a η i.val) ≠ 0
        exact fun h => hi (by rw [h,smul_zero])
      · change ψ (pts a η i.val) ≠ 0
        exact fun h => hj (by rw [h,smul_zero])
    obtain ⟨A,ha,h6,ok⟩ := tests B R hR hf G old
    refine ⟨A,ha,h6,?_⟩
    simp only [he,mulVec_smul]
    exact detects_smul _ _ ok k hk

theorem choose_ready [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ b : Square K I, ∃ θ B R f, Ready b θ B R f := by
  obtain ⟨c,θ,prep,av⟩ := full_preparation a hn
  obtain ⟨b,B,R,f,h⟩ := assemble c θ prep av
  exact ⟨b,θ,B,R,f,h⟩

theorem Ready.robust_at (R : Test K) (f : V K) (ready : Ready a η J R f)
    (hr : Fintype.card I = 37) : robust a η J :=
  fun G hg => ready.test G (intersect_after_deleting a η ready.core.hη ready.core.hnz hr G hg)

theorem reduce_high [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 37) :
    ∃ b : Square K I, ∃ θ B R f, Ready b θ B R f ∧
      finrank K (Z3 b θ B) ≤ 6 ∧ 4 ≤ finrank K (D3 b θ B) ∧
      3 * finrank K (D3 b θ B) + 8 * finrank K (projected b θ B) ≤ 62 := by
  obtain ⟨b,θ,B,R,f,ready⟩ := choose_ready a hn
  have fr := ready.core
  have cap := at_most_six b θ B ready.nonzero R fr hr (Ready.robust_at b θ B R f ready hr)
  obtain ⟨sum,_⟩ := budget b θ B fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz
  exact ⟨b,θ,B,R,f,ready,cap,by omega,(size_bound _ _ _ ready.nonzero _ fr hr).2.2⟩

end
end Rank38

#print axioms Rank38.reduce_high
