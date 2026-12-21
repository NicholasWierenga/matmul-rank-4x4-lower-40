module

public import BlockCross40

@[expose] public section

/-! Counting the active classes of a quiet lifted space with small growth. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {E L : Submodule K (I → K)}
open scoped Classical

theorem crossed_sum {C : Type*} [Fintype C] (p : Prepared a η)
    (base : B0 a η ≤ L) (sub : E ≤ L)
    (G : C → Set I) (dis : Pairwise (fun c d => Disjoint (G c) (G d)))
    (rank : ∀ c, ∀ i ∈ G c, (a.U i).rank ≤ 1)
    (size : ∀ c, (G c).ncard ≤ 2 * finrank K (coordinateSection K E (G c))) :
    (∑ c, finrank K (coordinateSection K E (G c))) + 24 ≤ 2 * finrank K L := by
  let O := ⨆ c, coordinateSection K E (G c)
  let D := O ⊓ B0 a η
  let H := ⋃ c, G c
  have inc : O ≤ E := iSup_le (fun _ => inf_le_left)
  have dim : finrank K O = ∑ c, finrank K (coordinateSection K E (G c)) :=
    finrank_iSup_eq_sum_of_iSupIndep _ (coordinateSections_iSupIndep E G dis)
  have cap : H.ncard ≤ 2 * finrank K O := by
    let W := Σ c, ↥(G c)
    have cover (i : H) : ∃ c, i.val ∈ G c := Set.mem_iUnion.mp i.property
    choose f hf using cover
    let F : H → W := fun i => ⟨f i,⟨i.val,hf i⟩⟩
    have inj : Function.Injective F := fun _ _ h =>
      Subtype.ext (congrArg (fun w : W => w.2.val) h)
    have le := Fintype.card_le_of_injective F inj
    unfold W at le
    rw [Fintype.card_sigma,Set.fintypeCard_eq_ncard] at le
    rw [dim,Finset.mul_sum]
    apply le.trans
    apply Finset.sum_le_sum
    intro i _
    rw [Set.fintypeCard_eq_ncard]
    exact size i
  have supp : O ≤ coordinateSection K E H := by
    apply iSup_le
    intro c b hb
    obtain ⟨h,hb'⟩ := mem_coordinateSection.mp hb
    exact mem_coordinateSection.mpr ⟨h,fun i hi => hb' i (fun j => hi (Set.mem_iUnion.mpr ⟨c,j⟩))⟩
  have cost := crossed_section (a:=a)
    (show D ≤ a.toCoefficients.beta.range from inf_le_right.trans (beta_sub a η)) H
    (fun b hb => (mem_coordinateSection.mp (supp hb.1)).2)
    (fun i hi => by obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hi; exact rank c i hc)
  have h := Submodule.finrank_sup_add_finrank_inf_eq O (B0 a η)
  rw [b_dim _ _ p.hη] at h
  have t := Submodule.finrank_mono (show O ⊔ B0 a η ≤ L from sup_le (inc.trans sub) base)
  unfold D at cost
  omega

theorem ordinary_rank {G : Set I} (i : I) (hi : i ∈ G)
    (p : Prepared a η) (hr : Fintype.card I = 39)
    (q : E ≤ quiet a η) (same : High39.Last.Class a η G)
    (nz : coordinateSection K E G ≠ ⊥) : (a.U i).rank ≤ 1 := by
  obtain ⟨pn,col⟩ := ordinary p hr same q nz i hi
  rw [← rank_transpose,matrix_rank_eq_finrank_rowRange]
  exact (Submodule.finrank_mono ((mem_matricesInto _ _).mp (col i hi))).trans_eq
    (finrank_span_singleton pn)


theorem no_quiet [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (base : B0 a η ≤ L) (silent : L ≤ quiet a η)
    (budget :
      (finrank K L ≤ 15 ∧ finrank K L ≤ finrank K (conductor L (Rank344.M a η)) + 2) ∨
      (finrank K L ≤ 17 ∧ finrank K L ≤ finrank K (conductor L (Rank344.M a η)) + 1)) :
    False := by
  let M := Rank344.M a η
  let E := M * conductor L M
  have sub : E ≤ L := mul_conductor_le M L
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite _
  let w := fun c : C => finrank K (coordinateRestriction M c.val).range - 1
  let G := fun c : C => if w c = 0 ∧ coordinateSection K E c.val ≠ ⊥ then c.val else ∅
  have part (c : C) (i : I) (hi : i ∈ G c) :
      G c = c.val ∧ High39.Last.Class a η c.val ∧ coordinateSection K E c.val ≠ ⊥ := by
    dsimp only [G] at hi ⊢
    split <;> rename_i h
    · have bound := h.1
      unfold w at bound
      exact ⟨rfl,class_of_rank p.h1 (Nat.sub_eq_zero_iff_le.mp bound),h.2⟩
    · rw [if_neg h] at hi
      exact False.elim hi
  have dis : Pairwise (fun c d => Disjoint (G c) (G d)) := by
    have inc (c : C) : G c ⊆ c.val := fun i hi => (part c i hi).1.le hi
    exact fun c d h => (coordinateBlocks_pairwise_disjoint E h).mono (inc c) (inc d)
  have rank (c : C) (i : I) (hi : i ∈ G c) : (a.U i).rank ≤ 1 := by
    obtain ⟨eq,same,nz⟩ := part c i hi
    exact ordinary_rank i (eq.le hi) p hr (sub.trans silent) same nz
  have size (c : C) : (G c).ncard ≤ 2 * finrank K (coordinateSection K E (G c)) := by
    rcases (G c).eq_empty_or_nonempty with empty|⟨i,hi⟩
    · rw [empty,Set.ncard_empty];omega
    obtain ⟨eq,same,nz⟩ := part c i hi
    obtain ⟨pn,col⟩ := ordinary p hr same (sub.trans silent) nz i (eq.le hi)
    rw [eq]
    exact (line_two a rect p.hn hr.le _ _ (finrank_span_singleton pn) col).trans
      (Nat.mul_le_mul_left 2 (Submodule.one_le_finrank_iff.mpr nz))
  have cap := crossed_sum p base sub G dis rank size
  have cost := saturated_total_connectivity_cost M L p.h1
  change (∑ c : C, w c) ≤ finrank K E - finrank K (conductor L M) at cost
  have high := Submodule.finrank_mono sub
  have lb := Submodule.finrank_mono (show conductor L M ≤ E from le_mul_of_one_mem _ _ p.h1)
  change (finrank K L ≤ 15 ∧ finrank K L ≤ finrank K (conductor L M) + 2) ∨
    (finrank K L ≤ 17 ∧ finrank K L ≤ finrank K (conductor L M) + 1) at budget
  have charge (b : ℕ) (lim : finrank K L ≤ 12 + b) :
      finrank K E ≤ (∑ c, finrank K (coordinateSection K E (G c))) +
        b * (∑ c : C, w c) := by
    rw [← sum_finrank_coordinateComponents E,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases yes : w c = 0 ∧ coordinateSection K E c.val ≠ ⊥
    · rw [show G c = c.val from if_pos yes]
      exact Nat.le_add_right _ _
    by_cases nz : coordinateSection K E c.val = ⊥
    · rw [nz,finrank_bot];omega
    have pos : 1 ≤ w c := Nat.one_le_iff_ne_zero.mpr (fun e => yes ⟨e,nz⟩)
    have d : finrank K (coordinateRestriction M c.val).range ≤ 3 := by
      obtain ⟨_,i,rfl⟩ := c
      exact (saturated_component_restriction_finrank_le M L p.h1 i).trans (by
        change finrank K E - finrank K (conductor L M) + 1 ≤ 3
        omega)
    have lo := section_bound p base sub c.val d
    have mul := Nat.mul_le_mul_left b pos
    omega
  rcases budget with budget|budget
  · have := charge 3 budget.1
    omega
  · have := charge 5 budget.1
    omega

end
end Length39.Four
