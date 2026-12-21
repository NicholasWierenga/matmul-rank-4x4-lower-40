module

public import NoPoint40

@[expose] public section

/-! A full quiet extension of the base grows by at least three even at
dimension 17. At equality of the saturated image the point blocks are
excluded individually. Otherwise the crossed estimate suffices. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Four
open High39.Growth
variable {E L : Submodule K (I → K)}
open scoped Classical

theorem no_quiet_two [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (base : B0 a η ≤ L) (silent : L ≤ quiet a η)
    (tr : Triples a η) (small : finrank K L ≤ 17)
    (near : finrank K L ≤ finrank K (conductor L (Rank344.M a η)) + 2) :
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
  change finrank K L ≤ finrank K (conductor L M) + 2 at near
  have charge (b : ℕ) (lim : finrank K L ≤ 12 + b) :
      finrank K E ≤ (∑ c, finrank K (coordinateSection K E (G c))) +
        b * (∑ c : C, w c) := by
    rw [← sum_finrank_coordinateComponents E,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases yes : w c = 0 ∧ coordinateSection K E c.val ≠ ⊥
    · rw [show G c = c.val from ite_eq_left yes]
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
  have bound := charge 5 small
  have eq : E = L := by
    apply Submodule.eq_of_le_of_finrank_le sub
    omega
  have zero (c : C) : coordinateSection K E (G c) = ⊥ := by
    have empty : G c = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,same,_⟩ := part c i hi
      obtain ⟨_,j,rfl⟩ := c
      apply DualGrowth.no_point_block rect p hr tr base silent j
      rw [← eq]
      exact same
    apply eq_bot_iff.mpr
    intro z hz
    exact funext (fun j => (mem_coordinateSection.mp hz).2 j (by rw [empty];simp))
  have hz : (∑ c, finrank K (coordinateSection K E (G c))) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [zero c,finrank_bot]
  rw [hz] at bound
  have lower := Submodule.finrank_mono base
  rw [b_dim _ _ p.hη] at lower
  omega

end Four
end
end Length39
#print axioms Length39.Four.no_quiet_two
