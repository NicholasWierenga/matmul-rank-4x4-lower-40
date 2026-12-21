module

public import Rank36
public import MMRank.StationaryConductorPlane

@[expose] public section

/-!
Injectivity on tests supported on an independent set of first coefficients.
This gives stationarity for the full conductor in a scheme of length at most 36.
-/
namespace Projection44
open Matrix Module MMRank
noncomputable section

variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable (a : Square K I)

theorem good_second (hn : ∀ i, a.V i ≠ 0) :
    ∃ s : V K, ∀ i, ∃ v : V K, a.toCoefficients.beta (vecMulVec s v) i ≠ 0 := by
  classical
  let ker : I → Submodule K (V K) := fun i => (a.V i).mulVecLin.ker
  have proper (i : I) : ker i ≠ ⊤ := by
    intro h
    have hz : (a.V i).mulVecLin = 0 := LinearMap.ker_eq_top.mp h
    apply hn i
    ext p q
    simpa [mulVecLin_apply] using congrFun (DFunLike.congr_fun hz (Pi.single q 1)) p
  obtain ⟨s,hs⟩ := Submodule.exists_forall_notMem_of_forall_ne_top ker proper
  refine ⟨s,?_⟩
  intro i
  have hi : a.V i *ᵥ s ≠ 0 := hs i
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ hi
  refine ⟨v,?_⟩
  change a.rotate.toCoefficients.alpha (hyperplaneInput s v).val i ≠ 0
  rw [Coefficients.alpha_hyperplaneInput_apply]
  change v ⬝ᵥ (a.V i *ᵥ s) ≠ 0
  rw [hv]
  exact one_ne_zero

theorem independent_test_dim (hn : ∀ i, a.V i ≠ 0) (F : Submodule K (V K))
    (G : Set I) (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F)
    (hi : LinearIndepOn K a.U G) :
    finrank K (a.toCoefficients.supportedTests G) ≤ finrank K F := by
  classical
  obtain ⟨s,hs⟩ := good_second a hn
  let T := a.toCoefficients.supportedTests G
  let r := ((Matrix.mulVecBilin K K).flip s).domRestrict T
  have hr : r.range ≤ F := by
    rintro _ ⟨C,rfl⟩
    have hc := (mem_matricesInto _ _).mp (a.supportedTests_columns F G hG C)
    exact hc ⟨s,by rw [Matrix.vecMulLinear_apply,vecMul_transpose]; rfl⟩
  have hinj : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C hc
    change C.val *ᵥ s = 0 at hc
    have hsup := (Coefficients.mem_supportedTests _ _ _).mp C.property
    apply Subtype.ext
    apply a.gamma_injective
    change a.toCoefficients.gamma C.val = a.toCoefficients.gamma 0
    rw [map_zero]
    funext i
    by_cases hg : i ∈ G
    · obtain ⟨v,hv⟩ := hs i
      let B := vecMulVec s v
      let c : I → K := fun j => a.toCoefficients.beta B j * a.toCoefficients.gamma C.val j
      have he : (∑ j, c j • a.U j) = 0 := by
        have h : (∑ j, c j • a.U j) = C.val * B := (a.rotate.exact_formula B C.val).symm
        rw [h,show B = vecMulVec s v from rfl,mul_vecMulVec,hc,zero_vecMulVec]
      have he' : (∑ j : G, c j.val • a.U j.val) = 0 := by
        refine Eq.trans (Eq.symm ?_) he
        apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
        intro j hj
        simp [c,hsup j hj]
      have hl : LinearIndependent K (fun j : G => a.U j.val) := hi
      have hz : c i = 0 := Fintype.linearIndependent_iff.mp hl (fun j => c j.val) he' ⟨i,hg⟩
      exact (mul_eq_zero.mp hz).resolve_left hv
    · exact hsup i hg
  have h := Submodule.finrank_mono hr
  rwa [LinearMap.finrank_range_of_inj hinj] at h

theorem no_three_basis (hn : ∀ i, a.V i ≠ 0)
    (F : Submodule K (V K)) (hF : finrank K F = 3)
    (G : Set I) (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F)
    (hlen : Fintype.card I ≤ 36) :
    finrank K (Submodule.span K (a.U '' G)) ≤ 11 := by
  classical
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have hb : ∀ i ∈ B, (a.U i).transpose ∈ matricesInto (S := Fin 4) F :=
    fun i hi => hG i (hB hi)
  have upper := independent_test_dim a hn F B hb hi
  have lower := a.supportedTests_exterior_budget F B hb (by rw [hF]; decide)
  rw [hF] at upper
  rw [Fintype.card_fin,hF] at lower
  have hc : B.ncard ≤ 11 := by omega
  have le : Submodule.span K (a.U '' G) ≤ Submodule.span K (a.U '' B) :=
    Submodule.span_le.mpr hs
  apply (Submodule.finrank_mono le).trans
  rw [Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard]
  exact hc

theorem full_nozero (hn : ∀ i, a.V i ≠ 0) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η) (hgen : MatrixColumnGeneric a.U η)
    (hlen : Fintype.card I ≤ 36) :
    ∀ m ∈ Rank344.M a η, ∀ w ∈ Rank344.D a η, m*w = 0 → m = 0 ∨ w = 0 := by
  intro m hm w hw he
  by_cases h0 : m = 0
  · exact Or.inl h0
  right
  by_contra hw0
  let D : Rank344.D a η := ⟨w,hw⟩
  let G := {i | w i ≠ 0}
  let M := Rank344.M a η
  let f := (LinearMap.mulRight K w).domRestrict M
  have hM : finrank K M = 4 := by
    have hF : finrank K (coordinateHyperplane η) = 3 := by
      have h := hyper_dim η hη
      omega
    rw [show M = Rank344.M a η from rfl,Rank344.M,a.finrank_alphaOn,hF,Fintype.card_fin]
  have hk : f.ker ≠ ⊥ := Submodule.ne_bot_iff _ |>.mpr
    ⟨⟨m,hm⟩,he,fun h => h0 (congrArg Subtype.val h)⟩
  have ht := f.finrank_range_add_finrank_ker
  have hp := Submodule.one_le_finrank_iff.mpr hk
  have hsize : finrank K (M.map (LinearMap.mulRight K w)) ≤ 3 := by
    rw [← LinearMap.range_domRestrict]
    exact Nat.le_of_add_le_add_right
      ((Nat.add_le_add_left hp _).trans (ht.trans hM).le)
  obtain ⟨F,hF,hcols,_⟩ := a.conductor_support_stationary_columns η hη hgen D
  change finrank K F = finrank K (M.map (LinearMap.mulRight K w)) at hF
  rw [← hF] at hsize
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F := hcols
  have pos : 1 ≤ finrank K F := by
    rw [hF]
    exact Submodule.one_le_finrank_iff.mpr (Submodule.ne_bot_iff _ |>.mpr
      ⟨w,⟨1,h1,one_mul _⟩,hw0⟩)
  by_cases h3 : finrank K F = 3
  · have cap := no_three_basis a hn F h3 G cols hlen
    have ht' := a.finrank_conductor_support_span η hη hgen D
    change finrank K (Submodule.span K (a.U '' G)) =
      Fintype.card (Fin 4) * finrank K (M.map (LinearMap.mulRight K w)) at ht'
    rw [← hF,h3,Fintype.card_fin] at ht'
    omega
  have hz : a.toCoefficients.supportedTests G = ⊥ := by
    by_cases heq : finrank K F = 1
    · exact (line_support a η hη h1 F G cols heq hlen).1
    · have he2 : finrank K F = 2 := Nat.le_antisymm
        (Nat.le_of_lt_succ (lt_of_le_of_ne hsize h3))
        (Nat.succ_le_of_lt (lt_of_le_of_ne pos (Ne.symm heq)))
      exact (plane_exclusion a η hη h1 F G cols he2 hlen).1
  obtain ⟨C,hc⟩ := conductor_le_of_one_mem a.toCoefficients.gamma.range _ h1 hw
  have hc' : C ∈ a.toCoefficients.supportedTests G := by
    rw [Coefficients.mem_supportedTests]
    intro i hi
    rw [hc]
    exact not_ne_iff.mp hi
  rw [hz,Submodule.mem_bot] at hc'
  exact hw0 (by rw [← hc,hc',map_zero])

theorem full_growth (hn : ∀ i, a.V i ≠ 0) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η) (hgen : MatrixColumnGeneric a.U η)
    (hlen : Fintype.card I ≤ 36) (hd : 0 < finrank K (Rank344.D a η)) :
    finrank K (Rank344.D a η) + 3 ≤ finrank K (Rank344.E a η) := by
  have hm : finrank K (Rank344.M a η) = 4 := by
    have hF : finrank K (coordinateHyperplane η) = 3 := by
      have h := hyper_dim η hη
      omega
    rw [Rank344.M,a.finrank_alphaOn,hF,Fintype.card_fin]
  have h := coordinate_product_growth_of_noZeroDivisors (Rank344.M a η) (Rank344.D a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp hd)
    (full_nozero a hn η hη h1 hgen hlen)
  rw [hm] at h
  unfold Rank344.E
  omega

end
end Projection44
