module

public import SharpLines40

@[expose] public section

/-! At length 39 full matrix modules with column support of dimension at most two are impossible. The stationary support argument therefore rules out zero divisors on projected first conductors. -/
namespace Length39.Small
open Projection44 Matrix MMRank Module Square39
noncomputable section

variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable (a : Square K I)

theorem no_module (rect : RectBound K 3 33) (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I ≤ 39)
    (F : Submodule K (V K)) (hf : 1 ≤ finrank K F) (hf' : finrank K F ≤ 2)
    (G : Set I) (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F) :
    finrank K (Submodule.span K (a.U '' G)) < 4*finrank K F := by
  classical
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have hb : ∀ i ∈ B, (a.U i).transpose ∈ matricesInto (S := Fin 4) F :=
    fun i hi => hG i (hB hi)
  have cap : B.ncard < 4*finrank K F := by
    by_cases h1 : finrank K F = 1
    · have small := Length39.line_two a rect hn hr B _ h1 hb
      omega
    by_cases h2 : finrank K F = 2
    · have ext := Length39.plane_count a hn hr B _ h2 hb
      omega
    omega
  have le : Submodule.span K (a.U '' G) ≤ Submodule.span K (a.U '' B) :=
    Submodule.span_le.mpr hs
  apply lt_of_le_of_lt (Submodule.finrank_mono le)
  rw [Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard]
  exact cap

variable (η : V K) (J : Chart K)

theorem projected_nozero (rect : RectBound K 3 33) (hn0 : a.toCoefficients.NonzeroTerms) (hη : η ≠ 0) (hηg : MatrixColumnGeneric a.U η)
    (hJ : Function.Injective J.vecMulLinear) (hg : Generic a η J)
    (h1 : (1 : I → K) ∈ M3 a η J) (hlen : Fintype.card I ≤ 39) :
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
  have cap := no_module a rect hn0 hlen _ hpos hsmall G cols
  have upper := Submodule.finrank_mono
    (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (evaluated a η G) hstat)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at upper
  exact cap.not_ge upper

end
end Length39.Small

#print axioms Length39.Small.projected_nozero
