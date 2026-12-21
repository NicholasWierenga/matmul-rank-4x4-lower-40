module

public import FullOverlap

@[expose] public section

/-! A support whose first matrices span the full space has at
least eight distinct normalized evaluations. No minimality is needed. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

theorem equal_points (hg : Generic a η J) (i j : I)
    (same : ∀ m ∈ M3 a η J, m i = m j) : pts a η i = pts a η j := by
  classical
  have hp : evaluated a η {i,j} ≠ ⊤ := by
    intro ht
    have hle := finrank_span_le_card (R := K) ((pts a η) '' ({i,j} : Set I))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hle
    have cap := hle.trans ((Set.ncard_image_le (f := pts a η) (s := {i,j})).trans
      (Set.ncard_insert_le i {j}))
    change finrank K (evaluated a η {i,j}) ≤ ({j} : Set I).ncard + 1 at cap
    rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Set.ncard_singleton] at cap
    contradiction
  have he : J *ᵥ pts a η i = J *ᵥ pts a η j := by
    funext k
    have hd := same (word a η J (Pi.single k 1)) ⟨_,rfl⟩
    rw [value,value,← dotProduct_mulVec,← dotProduct_mulVec,
      single_dotProduct,single_dotProduct,one_mul,one_mul] at hd
    exact hd
  let x : evaluated a η {i,j} := ⟨pts a η i,Submodule.subset_span ⟨i,by simp,rfl⟩⟩
  let y : evaluated a η {i,j} := ⟨pts a η j,Submodule.subset_span ⟨j,by simp,rfl⟩⟩
  have hxy : x = y := hg _ hp he
  exact congrArg Subtype.val hxy

abbrev evalLabel := Rank38.label (M3 a η J)

theorem lp_eq (hg : Generic a η J) (i j : I)
    (he : evalLabel a η J i = evalLabel a η J j) : pts a η i = pts a η j :=
  equal_points a η J hg i j (fun m hm => congrFun he ⟨m,hm⟩)

variable [Infinite K]
variable (R : Test K) (f : V K) (rd : Rank38.Ready a η J R f) (hr : Fintype.card I = 38)
include rd hr

theorem independent_labels (B : Set I) (ind : LinearIndepOn K a.U B) :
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
  have cap := line_count a rd.nonzero hr.le A L (finrank_span_singleton hp) cols
  have out : i.val ∉ ({j.val,k.val} : Set I) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨fun e => hij (Subtype.ext e),fun e => hik (Subtype.ext e)⟩
  unfold A at cap
  rw [Set.ncard_insert_of_notMem out,Set.ncard_pair (show j.val ≠ k.val from fun e => hjk (Subtype.ext e))] at cap
  omega

theorem full_labels (G : Set I) (span : finrank K (Submodule.span K (a.U '' G)) = 16) :
    8 ≤ (evalLabel a η J '' G).ncard := by
  classical
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have h := Submodule.finrank_mono (Submodule.span_le.mpr hs :
    Submodule.span K (a.U '' G) ≤ Submodule.span K (a.U '' B))
  rw [span,Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard] at h
  have le := independent_labels a η J R f rd hr B hi
  have sub := Set.ncard_le_ncard (Set.image_mono (f := evalLabel a η J) hB)
  omega

end
end Square39
