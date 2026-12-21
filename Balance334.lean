module

public import NoSurj334
public import Rows334

@[expose] public section

/-! The crossed rank sums and the twelve atom labels force one
coefficient pair of ranks two and two. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (a : Alg K I) (L : PencilSpace K)

theorem balanced (hr : Fintype.card I = 26) (h : Dense (Chosen a L 3)) :
    ∃ i, (a.U i).rank = 2 ∧ (a.V i).rank = 2 := by
  classical
  obtain ⟨t,ht,_⟩ := four_atoms a hr
  obtain ⟨G,hg,_,cnt⟩ := ExactAlgorithm.PhysicalAtom.union_rank_one t ht
  change G.card = 12 at hg
  by_contra! bad
  let cost (i : I) := (a.U i).rank + 2 * (a.V i).rank
  have total : 108 ≤ ∑ i, cost i := by
    simp only [cost,Finset.sum_add_distrib,← Finset.mul_sum]
    exact Nat.add_le_add (cross_sum a) (Nat.mul_le_mul_left 2 (cross_sum a.rotate))
  have high (i : I) : cost i ≤ 5 := by
    have v := v_rank a L hr h i
    have u := (a.U i).rank_le_card_height
    rw [Fintype.card_fin] at u
    unfold cost
    by_cases e : (a.V i).rank = 2
    · have n : (a.U i).rank ≠ 2 := fun hu => bad i hu e
      have c := first_cap a L h i e
      omega
    omega
  have g : ∑ i ∈ G, cost i ≤ 36 := by
    apply (Finset.sum_le_sum (g := fun _ => 3) (fun i hi => ?_)).trans
    · simp [hg]
    · unfold cost
      rw [(cnt i hi).1,(cnt i hi).2]
  have c : ∑ i ∈ Gᶜ, cost i ≤ 70 := by
    apply (Finset.sum_le_sum (g := fun _ => 5) (fun i _ => high i)).trans
    simp [Finset.card_compl,hr,hg]
  rw [← Finset.sum_add_sum_compl G] at total
  omega

end
end Rank334

#print axioms Rank334.balanced
