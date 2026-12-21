module

public import Part39

@[expose] public section

/-! Summing the projection bounds over the coordinate components
gives at most two output dimensions per saturated dimension.
Sixteen dimensions are required for multiplication itself. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


open scoped Classical
variable {E L : Submodule K (I → K)}

theorem double_cap (tr : Triples a η) (base : B0 a η ≤ L)
    (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1)
    (same : ∀ i, High39.Last.Class a η (coordinateComponent E i))
    (few : ∀ i, 2 ≤ finrank K (coordinateSection K E (coordinateComponent E i)) →
      (coordinateComponent E i).ncard ≤ 4) :
    finrank K (enlarged a η E) ≤ 2 * finrank K E := by
  let T := enlarged a η E
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite C
  let P (c : C) := coordinateProjection K c.val
  let W (c : C) := T.map (P c)
  let F : T →ₗ[K] (∀ c : C, W c) := LinearMap.pi
    (fun c => ((P c).domRestrict T).codRestrict (W c) (fun y => ⟨_,y.property,rfl⟩))
  have inj : Function.Injective F := by
    intro x y e
    apply Subtype.ext
    funext i
    let c : C := ⟨_,i,rfl⟩
    have h : P c x.val = P c y.val := congrArg Subtype.val (congrFun e c)
    simpa [P,c,mem_coordinateComponent_self] using congrFun h i
  have low := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at low
  have hi : (∑ c : C, finrank K (W c)) ≤
      ∑ c : C, 2 * finrank K (coordinateSection K E c.val) := by
    apply Finset.sum_le_sum
    rintro ⟨_,i,rfl⟩ _
    exact part_cap tr base sub near i (same i) (few i)
  rw [← Finset.mul_sum,sum_finrank_coordinateComponents] at hi
  exact low.trans hi

theorem lost_cap (tr : Triples a η) (prep : Prepared a η) (base : B0 a η ≤ L)
    (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1)
    (same : ∀ i, High39.Last.Class a η (coordinateComponent E i))
    (few : ∀ i, 2 ≤ finrank K (coordinateSection K E (coordinateComponent E i)) →
      (coordinateComponent E i).ncard ≤ 4) :
    16 + finrank K ↥(enlarged a η E ⊓ (gammaOut a).ker : Submodule K (I → K)) ≤ 2 * finrank K E := by
  have d := count_kernel (gammaOut a) (enlarged a η E)
  rw [all_outputs prep base sub near tr,finrank_top,
    show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at d
  exact d.le.trans (double_cap tr base sub near same few)

end
end Length39
#print axioms Length39.lost_cap
