module

public import Sharper

@[expose] public section

/-! Avoid both evaluated spans and column cores before choosing the
normalizing row. This order permits the additional genericity hypotheses. -/
namespace Projection44
open Matrix Module MMRank
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

def strong : Prop :=
  ∀ G, groupCore a G ≠ ⊤ → Function.Injective (J.mulVecLin.domRestrict (groupCore a G))

omit [Fintype I] in
theorem away {A : Type*} [Fintype A] [Infinite K] (L : A → Submodule K (V K)) :
    ∃ J : Chart K, ∃ R : Test K, J*R=1 ∧ ∀ i, L i ≠ ⊤ →
      Function.Injective (J.mulVecLin.domRestrict (L i)) := by
  classical
  let F : Option A → Submodule K (V K)
    | none => ⊥
    | some i => if L i = ⊤ then ⊥ else L i
  have proper (i : Option A) : F i ≠ ⊤ := by
    cases i with
    | none => exact bot_ne_top
    | some j =>
      dsimp [F]
      split
      · exact bot_ne_top
      · assumption
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F proper
  obtain ⟨B,R,hR,hker,_⟩ := chart_of_line f (by simpa [F] using hf none)
  refine ⟨B,R,hR,?_⟩
  intro i hi x y he
  have hx : x.val - y.val ∈ B.mulVecLin.ker := LinearMap.mem_ker.mpr
    (by rw [map_sub]; exact sub_eq_zero.mpr he)
  rw [hker,Submodule.mem_span_singleton] at hx
  obtain ⟨c,hc⟩ := hx
  by_cases h : c = 0
  · rw [h,zero_smul] at hc
    exact Subtype.ext (sub_eq_zero.mp hc.symm)
  · exfalso
    apply hf (some i)
    rw [show F (some i) = L i from ite_eq_right hi]
    apply (Submodule.smul_mem_iff _ h).mp
    rw [hc]
    exact Submodule.sub_mem _ x.property y.property

theorem nonzero_words [Infinite K] (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η) (hg : Generic a η J) :
    ∃ u : P3 K, ∀ i, word a η J u i ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := a.exists_normalizing_row η hη h1
  let ker := fun i => ((LinearMap.proj i).comp (word a η J)).ker
  have good (i : I) : ker i ≠ ⊤ := by
    have hn : a.U i *ᵥ η ≠ 0 := by
      intro h
      have := hx i
      rw [h,dotProduct_zero] at this
      exact zero_ne_one this
    have small : evaluated a η {i} ≠ ⊤ := by
      intro h
      have hd : finrank K (evaluated a η {i}) = 1 := by
        rw [evaluated,Set.image_singleton]
        exact finrank_span_singleton hn
      rw [h,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
      contradiction
    have hp : J *ᵥ (a.U i *ᵥ η) ≠ 0 := by
      intro h
      let v : evaluated a η {i} := ⟨_,Submodule.subset_span ⟨i,Set.mem_singleton i,rfl⟩⟩
      have he : v = 0 := hg _ small (show J.mulVecLin.domRestrict _ v =
        J.mulVecLin.domRestrict _ 0 by rw [map_zero]; exact h)
      exact hn (congrArg Subtype.val he)
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ hp
    intro h
    have hz : word a η J u i = 0 := LinearMap.mem_ker.mp
      (show u ∈ ker i by rw [h]; trivial)
    rw [value,← dotProduct_mulVec,hu] at hz
    exact one_ne_zero hz
  exact Submodule.exists_forall_notMem_of_forall_ne_top ker good

theorem eval_rescale (c : I → Kˣ) (G : Set I) :
    evaluated (a.rescale c) η G = evaluated a η G := by
  have eq (b : Square K I) : evaluated b η G =
      (Submodule.span K (b.U '' G)).map ((mulVecBilin K K).flip η) := by
    rw [Submodule.map_span,Set.image_image]; rfl
  rw [eq,eq]
  exact congrArg (fun T => Submodule.map ((mulVecBilin K K).flip η) T)
    (span_image_smul_eq a.U (fun i => ((c i)⁻¹ : Kˣ).val) (fun _ => Units.ne_zero _) G)

theorem core_rescale (c : I → Kˣ) (G : Set I) :
    groupCore (a.rescale c) G = groupCore a G :=
  congrArg matrixColumnCore
    (span_image_smul_eq a.U (fun i => ((c i)⁻¹ : Kˣ).val) (fun _ => Units.ne_zero _) G)

structure Frame (b : Square K I) (θ : V K) (B : Chart K) (R : Test K) : Prop where
  hη : θ ≠ 0
  hgen : MatrixColumnGeneric b.U θ
  hreg : regular b θ
  hn : ∀ i, b.V i ≠ 0
  hR : B*R=1
  hg : Generic b θ B
  hs : strong b B
  h1 : (1 : I → K) ∈ M3 b θ B
  hnz : ∀ m ∈ Rank344.M b θ, ∀ y ∈ B0 b θ, m*y = 0 → m = 0 ∨ y = 0

theorem frame_exists [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ b : Square K I, ∃ θ B R, Frame b θ B R := by
  classical
  obtain ⟨b,θ,hθ,hgen,hreg,hv,h1,hnz⟩ := choose_regular a hn
  let L := Sum.elim (evaluated b θ) (groupCore b)
  obtain ⟨B,R,hR,hs⟩ := away L
  have hg : Generic b θ B := fun G => hs (Sum.inl G)
  obtain ⟨u,hu⟩ := nonzero_words b θ B hθ h1 hg
  let c : I → Kˣ := fun i => Units.mk0 _ (hu i)
  refine ⟨b.rescale c,θ,B,R,hθ,?_,hreg,hv,hR,?_,?_,?_,?_⟩
  · exact (matrixColumnGeneric_smul_iff b.U (fun i => ((c i)⁻¹ : Kˣ).val)
      (fun i => Units.ne_zero _) θ).mpr hgen
  · intro G
    rw [eval_rescale]
    exact hg G
  · intro G
    rw [core_rescale]
    exact hs (Sum.inr G)
  · refine ⟨u,?_⟩
    funext i
    change (b.toCoefficients.rescale c).alpha (vecMulVec θ (u ᵥ* B)) i = 1
    rw [Coefficients.alpha_rescale]
    change ((c i)⁻¹ : Kˣ).val * (c i).val = 1
    simp
  · have he : Rank344.M (b.rescale c) θ =
        (Rank344.M b θ).map (coordinateScale (fun i => (c i)⁻¹)).toLinearMap :=
      b.toCoefficients.alphaOn_rescale c _
    rw [he]
    exact (coordinateScale_no_zero_divisors_iff _ _ _).mpr hnz

end
end Projection44
