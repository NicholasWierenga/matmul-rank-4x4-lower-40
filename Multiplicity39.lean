module

public import SharpLines40

@[expose] public section

/-! Use the common rank-one correction for repeated first factors. -/
namespace Length39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)
open Rank38 Square39
variable (η : V K) (J : Chart K)

theorem multiplicity_of_rect [Infinite K] {b : ℕ} (rect : RectBound K 3 b) (hn : a.toCoefficients.NonzeroTerms)
    (hη : η ≠ 0) (h1 : (1 : I → K) ∈ Rank344.M a η)
    (hr : Fintype.card I = 39) (G : Set I) (X : M4 K)
    (he : ∀ i ∈ G, a.U i = X) : G.ncard + b ≤ 36 := by
  classical
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η hη h1
  have hu0 : u ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    intro h
    have hh := hu i
    rw [h,zero_dotProduct] at hh
    exact zero_ne_one hh
  let A₀ := vecMulVec η u
  have unit (i : I) : trace (a.U i * A₀) = 1 :=
    (a.toCoefficients.alpha_hyperplaneInput_apply η u i).trans (hu i)
  let T := (↥Gᶜ ⊕ Fin 4)
  let inc : Fin 4 → T := Sum.inr
  let U : T → M4 K := Sum.elim (fun i => a.U i.val-X) (fun _ => X)
  let V' : T → M4 K := Sum.elim (fun i => a.V i.val) (fun j => vecMulVec η (Pi.single j 1))
  let W : T → M4 K := Sum.elim (fun i => a.W i.val) (fun j => vecMulVec (Pi.single j 1) u)
  have formula (A B : M4 K) : B*A = ∑ i, (trace (U i * A)*trace (V' i * B)) • W i := by
    let r := trace (X*A)
    let Y := A - r • A₀
    have tr (i : I) : trace (a.U i * Y) = trace ((a.U i-X)*A) := by
      rw [show Y = A - r • A₀ from rfl,Matrix.mul_sub,Matrix.mul_smul,trace_sub,
        trace_smul,unit,smul_eq_mul,mul_one,Matrix.sub_mul,trace_sub]
    have small : B*Y =
        ∑ i : ↥Gᶜ, (trace ((a.U i.val-X)*A)*trace (a.V i.val * B)) • a.W i.val := by
      rw [a.exact_formula]
      simp only [Coefficients.evaluate,tr]
      apply Finset.sum_congr_set Gᶜ _ _ (fun _ _ => rfl)
      intro i hi
      have hh : i ∈ G := by simpa using hi
      simp [he i hh]
    rw [Fintype.sum_sum_type]
    change B*A = (∑ i : ↥Gᶜ, (trace ((a.U i.val-X)*A)*trace (a.V i.val * B)) • a.W i.val) +
      (∑ j : Fin 4, (trace (X*A)*trace (vecMulVec η (Pi.single j 1) * B)) •
        vecMulVec (Pi.single j 1) u)
    rw [← small,rank_one_formula,show Y = A-r • A₀ from rfl,Matrix.mul_sub,Matrix.mul_smul]
    exact (sub_add_cancel _ _).symm
  let a' : Square K T := ⟨⟨U,V',W⟩,formula⟩
  let L := Submodule.span K {η}
  have hL : finrank K L = 1 := finrank_span_singleton hη
  have hin : Function.Injective inc := Sum.inr_injective
  have hl : LinearIndepOn K a'.rotate.U (Set.range inc) := by
    apply (linearIndepOn_range_iff hin _).mpr
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    obtain ⟨q,hq⟩ := Function.ne_iff.mp hη
    change (∑ j : Fin 4, c j • vecMulVec η (Pi.single j 1)) = 0 at hc
    have h := congrArg (fun A : M4 K => A q j) hc
    simp [Matrix.sum_apply,vecMulVec,Pi.single_apply] at h
    exact h.resolve_right hq
  have cols : ∀ i ∈ Set.range inc,
      (a'.rotate.U i).transpose ∈ matricesInto (S := Fin 4) L := by
    rintro _ ⟨j,rfl⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    change v ᵥ* (vecMulVec η (Pi.single j 1)).transpose ∈ L
    rw [vecMul_transpose,vecMulVec_mulVec,op_smul_eq_smul]
    exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton η))
  have vn : ∀ i, a'.rotate.V i ≠ 0 := by
    rintro (i|j)
    · exact (hn i.val).2.2
    · apply mt (outerProduct_eq_zero_iff _ _).mp
      exact not_or.mpr ⟨by simp,hu0⟩
  have low := external a'.rotate L (Set.range inc) cols hL (r := b) rect
  have high := independent_test_dim a'.rotate vn L (Set.range inc) cols hl
  rw [hL] at high
  have hcard : Fintype.card T = Gᶜ.ncard + 4 := by
    unfold T
    rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,Fintype.card_fin]
  rw [Set.ncard_range_of_injective hin,Nat.card_eq_fintype_card,Fintype.card_fin,hcard] at low
  have hg := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at hg
  omega

theorem multiplicity39 [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hη : η ≠ 0) (h1 : (1 : I → K) ∈ Rank344.M a η)
    (hr : Fintype.card I = 39) (G : Set I) (X : M4 K)
    (he : ∀ i ∈ G, a.U i = X) : G.ncard ≤ 4 := by
  have h := multiplicity_of_rect a η Rank39.rectangular_three hn hη h1 hr G X he
  omega

theorem proportional_three [Infinite K] (rect : RectBound K 3 33)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39)
    (G : Set I) (X : M4 K) (he : ∀ i ∈ G, ∃ c : K, a.U i = c • X) :
    G.ncard ≤ 3 := by
  obtain ⟨c,core,y,hy,hF,_⟩ := a.exists_normalized_hyperplane_with_columns hn (by decide)
  have h1 := core.one_mem
  rw [hF] at h1
  obtain ⟨u,hu⟩ := (a.rescale c).exists_normalizing_row y hy h1
  let A₀ := vecMulVec y u
  have unit (i : I) : trace ((a.rescale c).U i * A₀) = 1 :=
    ((a.rescale c).toCoefficients.alpha_hyperplaneInput_apply y u i).trans (hu i)
  have eq (i : I) (hi : i ∈ G) : (a.rescale c).U i = (trace (X * A₀))⁻¹ • X := by
    obtain ⟨t,ht⟩ := he i hi
    obtain ⟨b,hb⟩ : ∃ b : K, (a.rescale c).U i = b • X := by
      refine ⟨((c i)⁻¹ : Kˣ).val * t,?_⟩
      change ((c i)⁻¹ : Kˣ).val • a.U i = _
      rw [ht,mul_smul]
    have h := unit i
    rw [hb,Matrix.smul_mul,trace_smul,smul_eq_mul] at h
    rw [hb,eq_inv_of_mul_eq_one_left h]
  have h := multiplicity_of_rect (a.rescale c) y rect core.nonzero_terms hy h1 hr G _ eq
  omega

end
end Length39
#print axioms Length39.proportional_three
