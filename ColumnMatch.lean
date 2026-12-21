module

public import MatchedMotion

@[expose] public section

/-! A generic second column turns linear agreement between two
evaluations into linear agreement on every column. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


abbrev Rect (K I : Type*) [Field K] [Fintype I] :=
  ExactAlgorithm K (Fin 3) (Fin 4) (Fin 4) I

variable (a : Rect K I) (η θ : V K)

abbrev points (i : I) : Three K := a.U i *ᵥ η

def matching (S : Set I) : Submodule K (V K) where
  carrier := {y | ∃ A : Square3 K, ∀ i ∈ S, A *ᵥ points a η i = points a y i}
  add_mem' := by
    rintro x y ⟨A,hA⟩ ⟨B,hB⟩
    exact ⟨A+B,fun i hi => by rw [add_mulVec,hA _ hi,hB _ hi]; exact (mulVec_add _ _ _).symm⟩
  zero_mem' := ⟨0,by intros; simp [points]⟩
  smul_mem' := by
    rintro c x ⟨A,hA⟩
    exact ⟨c • A,fun i hi => by rw [smul_mulVec,hA _ hi]; exact (mulVec_smul _ c _).symm⟩

def regularMatch : Prop := ∀ S : Set I, θ ∈ matching a η S → matching a η S = ⊤

theorem match_span (S : Set I) (h : matching a η S = ⊤) :
    finrank K (Submodule.span K (a.U '' S)) ≤ 3 := by
  have ex (j : Fin 4) : ∃ A : Square3 K, ∀ i ∈ S,
      A *ᵥ points a η i = points a (Pi.single j 1) i :=
    (show Pi.single j (1 : K) ∈ matching a η S by rw [h]; trivial)
  choose T ht using ex
  let g : Three K →ₗ[K] Chart K :=
    { toFun x := Matrix.of fun r j => (T j *ᵥ x) r
      map_add' := by intros; ext; simp [mulVec_add]
      map_smul' := by intros; ext; simp [mulVec_smul] }
  have sub : Submodule.span K (a.U '' S) ≤ g.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨points a η i,?_⟩
    ext r j
    change (T j *ᵥ points a η i) r = _
    rw [ht _ i hi]
    simp [points]
  have d := (Submodule.finrank_mono sub).trans g.finrank_range_le
  simpa [Three] using d

theorem match_impossible (hr : Fintype.card I = 31) (m : regularMatch a η θ)
    (S : Set I) (big : 24 ≤ S.ncard)
    (T : Square3 K) (e : ∀ i ∈ S, T *ᵥ points a η i = points a θ i) : False := by
  classical
  have small := match_span a η S (m _ ⟨T,e⟩)
  have full : Submodule.span K (Set.range a.U) = ⊤ := by
    by_contra h
    obtain ⟨A,hA,hz⟩ := exists_nonzero_trace_annihilator _ h
    apply hA
    apply a.alpha_injective
    rw [map_zero]
    funext i
    exact hz _ (Submodule.subset_span (Set.mem_range_self i))
  have cover : a.U '' S ∪ a.U '' Sᶜ = Set.range a.U := by
    rw [← Set.image_union,Set.union_compl_self,Set.image_univ]
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (a.U '' S)) (Submodule.span K (a.U '' Sᶜ))
  rw [← Submodule.span_union,cover,full,finrank_top,Module.finrank_matrix,
    Fintype.card_fin,Fintype.card_fin,finrank_self] at h
  have cap := finrank_span_le_card (R := K) (a.U '' Sᶜ)
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at cap
  have hi := cap.trans Set.ncard_image_le
  have card := Set.ncard_compl_add_ncard S
  rw [Nat.card_eq_fintype_card,hr] at card
  omega

theorem column_contradiction [IsAlgClosed K] (hr : Fintype.card I = 31)
    (m : regularMatch a η θ) (hu : triples (points a η)) (hv : triples (points a θ))
    (nz : ∀ i, points a η i ≠ 0)
    (varies : ∀ S : Set I, 27 ≤ S.ncard → ∃ i ∈ S, points a θ i ∉ Submodule.span K {points a η i})
    (W : Set K) (hw : W.Infinite)
    (rel : ∀ t ∈ W, ∃ S : Set I, 27 ≤ S.ncard ∧ relates (points a η) (points a (η+t • θ)) S) :
    False := by
  have eq (t : K) : points a (η+t • θ) = interpolateRows (points a η) (points a θ) t := by
    funext i
    simp [points,interpolateRows,mulVec_add,mulVec_smul]
  obtain ⟨S,hs,A,he⟩ := matched_motion _ _ hu hv nz varies W hw
    (by intro t ht; rw [← eq]; exact rel t ht)
  exact match_impossible a η θ hr m _ hs A he

end
end Rank39
