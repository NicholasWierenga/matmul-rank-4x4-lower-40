module

public import FixedCode40

@[expose] public section

/-! Enough distinct directions on the active support. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)
variable [Infinite K]
variable (rect : RectBound K 3 33) (R : Test K) (f : V K) (rd : Rank38.Ready a η J R f) (hr : Fintype.card I = 39)
include rect rd hr

theorem count_independent (B : Set I) (ind : LinearIndepOn K a.U B) :
    B.ncard ≤ 2 * (evalLabel a η J '' B).ncard := by
  classical
  by_contra! big
  let x := fun i : B => evalLabel a η J i.val
  rw [Set.image_eq_range,← Set.fintypeCard_eq_ncard B] at big
  obtain ⟨i,j,k,hij,hik,hjk,ej,ek⟩ := Rank39.triple_fiber x big
  have pj := lp_eq a η J rd.core.hg _ _ ej
  have pk := lp_eq a η J rd.core.hg _ _ ek
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η rd.core.hη (M_sub a η J rd.core.h1)
  have hp : pts a η i.val ≠ 0 := by
    intro h
    have h' := hu i.val
    rw [show a.U i.val *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  let L := Submodule.span K {pts a η i.val}
  have line (l : B) (ne : i ≠ l) (he : pts a η i.val = pts a η l.val) :
      (a.U i.val).transpose ∈ matricesInto (S := Fin 4) L ∧
      (a.U l.val).transpose ∈ matricesInto (S := Fin 4) L := by
    have gen := rd.hdir i.val l.val (by
      intro r s
      rw [show a.U i.val *ᵥ η = a.U l.val *ᵥ η from he,mul_comm])
    have hli : LinearIndependent K (fun b : B => a.U b.val) := ind
    exact common_columns _ _ η _ hp rfl he.symm (fun e => ne (hli.injective e)) gen
  have l1 := line j hij pj
  have l2 := line k hik pk
  let A := ({i.val,j.val,k.val} : Set I)
  have cols (b : I) (hb : b ∈ A) : (a.U b).transpose ∈ matricesInto (S := Fin 4) L := by
    simp only [A,Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl|rfl
    · exact l1.1
    · exact l1.2
    · exact l2.2
  have cap := Length39.line_two a rect rd.nonzero hr.le A L (finrank_span_singleton hp) cols
  have out : i.val ∉ ({j.val,k.val} : Set I) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨fun e => hij (Subtype.ext e),fun e => hik (Subtype.ext e)⟩
  unfold A at cap
  rw [Set.ncard_insert_of_notMem out,Set.ncard_pair (show j.val ≠ k.val from fun e => hjk (Subtype.ext e))] at cap
  omega

theorem support_directions (G : Set I) (span : 13 ≤ finrank K (Submodule.span K (a.U '' G))) :
    7 ≤ (evalLabel a η J '' G).ncard := by
  classical
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have h := Submodule.finrank_mono (Submodule.span_le.mpr hs :
    Submodule.span K (a.U '' G) ≤ Submodule.span K (a.U '' B))
  have h := span.trans h
  rw [Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard] at h
  have le := count_independent a η J rect R f rd hr B hi
  have sub := Set.ncard_le_ncard (Set.image_mono (f := evalLabel a η J) hB)
  omega

end
end Length39.Small


