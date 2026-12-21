module

public import AmpleBasis

@[expose] public section

/-! Choose a center simultaneously for all ample supports. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
def safeAmple (p : I → V K) (J : Chart K) : Prop :=
  ∀ G : Set I, ample (fun i : G => p i.val) →
    ∃ A ⊆ G, A.ncard ≤ 6 ∧ detects (fun i => J *ᵥ p i) A

theorem ample_centers [Infinite K] {D : Type*} [Fintype D] (L : D → Submodule K (V K))
    (p : I → V K) :
    ∃ f : V K, f ≠ 0 ∧ (∀ i, L i ≠ ⊤ → f ∉ L i) ∧
      ∀ J : Chart K, ∀ R : Test K, J*R=1 → J *ᵥ f = 0 → safeAmple p J := by
  classical
  let Good := {G : Set I // ample (fun i : G => p i.val)}
  have basis (G : Good) := ample_frame _ G.property
  choose e b hb extra using basis
  choose i j h using extra
  let x := fun G : Good => (e G).symm (p (i G).val)
  let y := fun G : Good => (e G).symm (p (j G).val)
  obtain ⟨g,hg,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K))
    (Option.elim' (⊥ : Submodule K (V K)) L)
  obtain ⟨q,hq,he⟩ := polynomial_open_finset
    (fun G : Good => centerTest (e G) (x G) (y G))
    (fun G => center_nonzero _ _ _ (h G))
  obtain ⟨f,hf⟩ := exists_eval_all_ne_zero (fun _ : Unit => g*q) (fun _ => mul_ne_zero hg hq)
  have ht := hf ()
  rw [map_mul,mul_ne_zero_iff] at ht
  have avoid (k : Option D) (nk : Option.elim' (⊥ : Submodule K (V K)) L k ≠ ⊤) :
      f ∉ Option.elim' (⊥ : Submodule K (V K)) L k := by
    intro hm
    apply nk
    apply top_unique
    intro z _
    simpa only [one_mulVec] using good f ht.1 k () (by simpa only [one_mulVec] using hm) z
  refine ⟨f,by simpa using avoid none bot_ne_top,fun k => avoid (some k),?_⟩
  intro J R hR hk G hG
  let t : Good := ⟨G,hG⟩
  have test := he f ht.2 t
  rw [center_eval,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at test
  let idx := fun k => (b t k).val
  let B := insert (i t).val (insert (j t).val (Set.range idx))
  refine ⟨B,?_,?_,?_⟩
  · rintro l (rfl|rfl|⟨k,rfl⟩)
    · exact (i t).property
    · exact (j t).property
    · exact (b t k).property
  · have hle : (Set.range idx).ncard ≤ 4 := by
      rw [← Set.image_univ]
      apply (Set.ncard_image_le (s := Set.univ) (f := idx)).trans
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
    have h1 := Set.ncard_insert_le (j t).val (Set.range idx)
    have h2 := Set.ncard_insert_le (i t).val (insert (j t).val (Set.range idx))
    unfold B
    omega
  · exact projects_off_conic p J R hR (e t) idx (hb t) ((e t).symm f)
      (fun k => test.2 k (Finset.mem_univ _)) (by rw [LinearEquiv.apply_symm_apply,hk])
      _ _ test.1

variable (η : V K)
theorem ample_assemble [Infinite K] (prep : Prepared a η)
    (av : ∀ G, η ∈ secondCols a G → secondCols a G = ⊤) :
    ∃ b : Square K I, ∃ B R f, Ready b η B R f ∧ safeAmple (pts b η) B := by
  classical
  let T := Sum.elim (Sum.elim (evaluated a η) (groupCore a))
    (Sum.elim (fun i => (a.W i).mulVecLin.ker)
      (fun G => coordinateOrthogonal (thirdRows a G)))
  obtain ⟨f,hf0,away,tests⟩ := ample_centers T (pts a η)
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
  have safe : safeAmple (pts (a.rescale c) η) B := by
    intro G hit
    have he (i) : pts (a.rescale c) η i = k i • pts a η i := smul_mulVec _ _ _
    simp only [he] at hit
    have old := ample_unscale (fun i : G => pts a η i.val) (fun i => k i.val) hit
    obtain ⟨A,ha,h6,ok⟩ := tests B R hR hf G old
    refine ⟨A,ha,h6,?_⟩
    simp only [he,mulVec_smul]
    exact detects_smul _ _ ok k hk
  refine ⟨a.rescale c,B,R,f,⟨fr,a.nonzeroTerms_rescale c prep.hn,
    direction_scale a.U η prep.hdir k hk,hf,?_,av,?_,?_⟩,?_⟩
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
  · exact fun G hit => safe G (ample_of_overlap _ hit)
  · exact safe

theorem ample_ready [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ b : Square K I, ∃ θ B R f, Ready b θ B R f ∧ safeAmple (pts b θ) B := by
  obtain ⟨c,θ,prep,av⟩ := full_preparation a hn
  obtain ⟨b,B,R,f,h⟩ := ample_assemble c θ prep av
  exact ⟨b,θ,B,R,f,h⟩


end
end Square39
