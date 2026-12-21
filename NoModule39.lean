module

public import SquareSupport

@[expose] public section

/-! Rule out full matrix modules with columns in a proper space.
The projected and full stationarity calculations of the preceding
projects then give both no-zero-divisor statements at length 38. -/
namespace Square39
open Projection44 Matrix MMRank Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable (a : Square K I)

theorem no_module (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I ≤ 38)
    (F : Submodule K (V K)) (hf : 1 ≤ finrank K F) (hf' : finrank K F ≤ 3)
    (G : Set I) (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F) :
    finrank K (Submodule.span K (a.U '' G)) < 4*finrank K F := by
  classical
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have hb : ∀ i ∈ B, (a.U i).transpose ∈ matricesInto (S := Fin 4) F :=
    fun i hi => hG i (hB hi)
  have cap : B.ncard < 4*finrank K F := by
    by_cases h1 : finrank K F = 1
    · have small := line_count a hn hr B _ h1 hb
      omega
    by_cases h2 : finrank K F = 2
    · have ext := plane_count a hn hr B _ h2 hb
      omega
    have h3 : finrank K F = 3 := by omega
    by_contra! no
    obtain ⟨A,hA,h12⟩ := Set.exists_subset_card_eq (by omega : 12 ≤ B.ncard)
    have small := sparse_support a hn hr A (hi.mono hA) h12.le
    have ext := a.supportedTests_exterior_budget F A (fun i hi => hb i (hA hi))
      (by rw [h3]; decide)
    rw [Fintype.card_fin,h3] at ext
    omega
  have le : Submodule.span K (a.U '' G) ≤ Submodule.span K (a.U '' B) :=
    Submodule.span_le.mpr hs
  apply lt_of_le_of_lt (Submodule.finrank_mono le)
  rw [Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard]
  exact cap

theorem full_nozero38 (hn : a.toCoefficients.NonzeroTerms) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η) (hgen : MatrixColumnGeneric a.U η)
    (hlen : Fintype.card I ≤ 38) :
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
  have cap := no_module a hn hlen F pos hsize G cols
  have heq := a.finrank_conductor_support_span η hη hgen D
  change finrank K (Submodule.span K (a.U '' G)) =
    Fintype.card (Fin 4) * finrank K (M.map (LinearMap.mulRight K w)) at heq
  rw [← hF,Fintype.card_fin] at heq
  exact cap.ne heq

variable (η : V K) (J : Chart K)

theorem projected_nozero38 (hn0 : a.toCoefficients.NonzeroTerms) (hη : η ≠ 0) (hηg : MatrixColumnGeneric a.U η)
    (hJ : Function.Injective J.vecMulLinear) (hg : Generic a η J)
    (h1 : (1 : I → K) ∈ M3 a η J) (hlen : Fintype.card I ≤ 38) :
    ∀ m ∈ M3 a η J, ∀ w ∈ D3 a η J, m * w = 0 → m = 0 ∨ w = 0 := by
  rintro _ ⟨u,rfl⟩ w hw he
  by_cases hu : u = 0
  · exact Or.inl (by rw [hu,map_zero])
  right
  by_contra hn
  let G := {i | w i ≠ 0}
  have hz (i) (hi : i ∈ G) : word a η J u i = 0 :=
    (mul_eq_zero.mp (congrFun he i)).resolve_right hi
  obtain ⟨hp,hsmall⟩ := small_span a η J hJ hg G u hu hz
  have hstat : evaluated a η G ≤ groupCore a G := stationary a η J hη hg ⟨w,hw⟩ hp
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) (evaluated a η G) := by
    intro i hi
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [Matrix.vecMulLinear_apply,vecMul_transpose]
    exact core_le a η hη G (hηg G i hi (hstat (Submodule.subset_span ⟨i,hi,rfl⟩)) x)
  have hfull := M_sub a η J h1
  have hpos : 1 ≤ finrank K (evaluated a η G) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    obtain ⟨x,hx⟩ := a.exists_normalizing_row η hη hfull
    apply Submodule.one_le_finrank_iff.mpr
    intro eq
    have hm : a.U i *ᵥ η ∈ evaluated a η G := Submodule.subset_span ⟨i,hi,rfl⟩
    rw [eq,Submodule.mem_bot] at hm
    have e := hx i
    rw [hm,dotProduct_zero] at e
    exact zero_ne_one e
  have cap := no_module a hn0 hlen _ hpos (hsmall.trans (by decide)) G cols
  have upper := Submodule.finrank_mono
    (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (evaluated a η G) hstat)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at upper
  exact cap.not_ge upper

theorem size_bound (hn : a.toCoefficients.NonzeroTerms) (R : Test K)
    (fr : Frame a η J R) (hr : Fintype.card I = 38) :
    finrank K (Rank344.E a η) ≤ 6 ∧ finrank K (Rank344.D a η) ≤ 3 ∧
    3 * finrank K (D3 a η J) + 8 * finrank K (projected a η J) ≤ 65 := by
  have hf := full_strict a η fr.hη fr.hreg fr.hnz
  have he : finrank K (Rank344.E a η) ≤ 6 := by omega
  have hd : finrank K (Rank344.D a η) ≤ 3 := by
    by_cases h : 0 < finrank K (Rank344.D a η)
    · have hm : finrank K (Rank344.M a η) = 4 := by
        have hF : finrank K (coordinateHyperplane η) = 3 := by
          have hh := hyper_dim η fr.hη
          omega
        rw [Rank344.M,a.finrank_alphaOn,hF,Fintype.card_fin]
      have growth := coordinate_product_growth_of_noZeroDivisors (Rank344.M a η) (Rank344.D a η)
        (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp h)
        (full_nozero38 a hn η fr.hη (M_sub a η J fr.h1) fr.hgen hr.le)
      unfold Rank344.E at he
      omega
    · omega
  refine ⟨he,hd,?_⟩
  obtain ⟨m,hm,hspan⟩ := fourth a η J fr.hη (rows_inj J R fr.hR)
  have ht := finrank_range_add_le_of_injective (tests a η J) (enlarged a η J m).range.subtype
    (enlarged a η J m).range.subtype_injective
  rw [tests_range,Module.finrank_fintype_fun_eq_card] at ht
  have lo := projected_strict a η J fr.hη fr.hreg R fr.hR fr.hnz
  have hi := enlarged_cap a η J fr.hη m hm
  have size := enlarged_size a η J m hspan
  omega

end
end Square39
