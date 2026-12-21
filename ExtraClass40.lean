module

public import QuietCross40

@[expose] public section

/-!
# Two disjoint blocks

If a rank-one coordinate block is present, a disjoint rank-two block
has at most three dimensions in any sixteen-space containing the base
code. A common multiplier kills the two blocks.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K}
variable {E L : Submodule K (I → K)}
open scoped Classical

theorem shared_zero (p : Prepared a η) {G H : Set I}
    (dg : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 2)
    (dh : finrank K (coordinateRestriction (Rank344.M a η) H).range ≤ 1) :
    ∃ m ∈ Rank344.M a η, m ≠ 0 ∧ ∀ i ∈ G ∪ H, m i = 0 := by
  let M := Rank344.M a η
  have dm : finrank K M = 4 := by
    unfold M
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ p.hη),Fintype.card_fin]
  let T := (coordinateRestriction M G).rangeRestrict.prod (coordinateRestriction M H).rangeRestrict
  have dim := T.range.finrank_le
  rw [finrank_prod] at dim
  have size := T.finrank_range_add_finrank_ker
  change finrank K (coordinateRestriction M G).range ≤ 2 at dg
  change finrank K (coordinateRestriction M H).range ≤ 1 at dh
  obtain ⟨m,hm,mn⟩ := T.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  refine ⟨m.val,m.property,fun h => mn (Subtype.ext h),?_⟩
  rintro i (hi|hi)
  · exact congrFun (congrArg Subtype.val (congrArg Prod.fst (LinearMap.mem_ker.mp hm))) ⟨i,hi⟩
  · exact congrFun (congrArg Subtype.val (congrArg Prod.snd (LinearMap.mem_ker.mp hm))) ⟨i,hi⟩

theorem shared_cost (p : Prepared a η) (base : B0 a η ≤ L) (sub : E ≤ L)
    (small : finrank K L ≤ 16) {G H : Set I} (dis : Disjoint G H)
    (dg : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 2)
    (dh : finrank K (coordinateRestriction (Rank344.M a η) H).range ≤ 1)
    (nz : coordinateSection K E H ≠ ⊥) :
    finrank K (coordinateSection K E G) ≤ 3 := by
  obtain ⟨m,hm,mn,kill⟩ := shared_zero p dg dh
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp nz
  let S := coordinateSection K E G
  let T := coordinateSection K E (G ∪ H)
  have ht : S < T := by
    refine lt_of_le_not_ge ?_ ?_
    · intro y hy
      obtain ⟨ey,off⟩ := mem_coordinateSection.mp hy
      exact mem_coordinateSection.mpr ⟨ey,fun i hi => off i (fun h => hi (Or.inl h))⟩
    intro back
    obtain ⟨ex,off⟩ := mem_coordinateSection.mp hx
    have xt : x ∈ T := mem_coordinateSection.mpr
      ⟨ex,fun i hi => off i (fun h => hi (Or.inr h))⟩
    apply xn
    funext i
    by_cases hi : i ∈ H
    · exact (mem_coordinateSection.mp (back xt)).2 i (fun h => Set.disjoint_left.mp dis h hi)
    exact off i hi
  have eq : T ⊓ B0 a η = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    have z : m * y = 0 := by
      funext i
      rw [Pi.mul_apply,Pi.zero_apply]
      by_cases hi : i ∈ G ∪ H
      · rw [kill i hi,zero_mul]
      rw [(mem_coordinateSection.mp hy.1).2 i hi,mul_zero]
    exact (p.hnz _ hm y hy.2 z).resolve_left mn
  have bound := (Submodule.finrank_mono (show T ⊔ B0 a η ≤ L from
    sup_le (inf_le_left.trans sub) base)).trans small
  have width := Submodule.finrank_sup_add_finrank_inf_eq T (B0 a η)
  rw [eq,b_dim _ _ p.hη,finrank_bot] at width
  have lt := Submodule.finrank_lt_finrank_of_lt ht
  change finrank K S ≤ 3
  omega

open Length39.Four

/-- For a quiet sixteen-space the conductor loses at least three dimensions. -/
theorem sixteen [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (base : B0 a η ≤ L) (silent : L ≤ quiet a η)
    (sizeL : finrank K L = 16)
    (big : 14 ≤ finrank K (conductor L (Rank344.M a η))) :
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
    · rw [ite_eq_right h] at hi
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

  change 14 ≤ finrank K (conductor L M) at big
  have charge (b : ℕ) (limit : ∀ c : C, 1 ≤ w c →
      finrank K (coordinateSection K E c.val) ≤ b * w c) :
      finrank K E ≤ (∑ c, finrank K (coordinateSection K E (G c))) + b * (∑ c : C, w c) := by
    rw [← sum_finrank_coordinateComponents E,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases yes : w c = 0 ∧ coordinateSection K E c.val ≠ ⊥
    · rw [show G c = c.val from ite_eq_left yes]
      exact Nat.le_add_right _ _
    by_cases nz : coordinateSection K E c.val = ⊥
    · rw [nz,finrank_bot];omega
    exact le_add_left (limit c (Nat.one_le_iff_ne_zero.mpr (fun e => yes ⟨e,nz⟩)))
  have four (c : C) : finrank K (coordinateSection K E c.val) ≤ 4 := by
    have d : finrank K (coordinateRestriction M c.val).range ≤ 3 := by
      obtain ⟨_,i,rfl⟩ := c
      exact (saturated_component_restriction_finrank_le M L p.h1 i).trans (by
        change finrank K E - finrank K (conductor L M) + 1 ≤ 3
        omega)
    have lo := section_bound p base sub c.val d
    omega
  have force := charge 4 (fun c hc => (four c).trans (by omega))
  obtain ⟨d,dd,live⟩ : ∃ d : C, w d = 0 ∧ coordinateSection K E d.val ≠ ⊥ := by
    by_contra no
    have empty (d : C) : G d = ∅ := ite_eq_right (fun h => no ⟨d,h⟩)
    have clear : coordinateSection K E ∅ = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      exact funext (fun j => (mem_coordinateSection.mp hy).2 j (by simp))
    have nil : (∑ c : C, finrank K (coordinateSection K E (G c))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [empty,clear,finrank_bot]
    rw [nil] at force
    omega
  have improve := charge 3 (by
    intro c hc
    by_cases low : w c = 1
    · have cd : c ≠ d := by rintro rfl; omega
      have dy : finrank K (coordinateRestriction M c.val).range ≤ 2 := by
        unfold w at low
        omega
      rw [low,mul_one]
      exact shared_cost p base sub sizeL.le (coordinateBlocks_pairwise_disjoint E cd)
        dy (Nat.sub_eq_zero_iff_le.mp dd) live
    exact (four c).trans (by omega))
  omega

end
end Length39.Three

#print axioms Length39.Three.sixteen
