module

public import NinePool

@[expose] public section

/-! In a one-dimensional extension of a no-zero-divisor code,
growth at most two permits only two conductor dimensions. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

variable (M N : Submodule K (I → K))

def VeryShort : Prop := ∀ m ∈ M, m ≠ 0 → finrank K (lost N m) ≤ 1

theorem section_single (dm : finrank K M = 4) (small : VeryShort M N)
    (E : Submodule K (I → K)) (sub : E ≤ N)
    (G : Set I) (dg : finrank K (coordinateRestriction M G).range ≤ 3) :
    finrank K (coordinateSection K E G) ≤ 1 := by
  have d := (coordinateRestriction M G).finrank_range_add_finrank_ker
  have ne : (coordinateRestriction M G).ker ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at d
    omega
  obtain ⟨m,hm,mn⟩ := Submodule.ne_bot_iff _ |>.mp ne
  have inc : coordinateSection K E G ≤ lost N m.val := by
    intro x hx
    obtain ⟨he,hg⟩ := mem_coordinateSection.mp hx
    refine ⟨sub he,?_⟩
    change m.val * x = 0
    funext j
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases hj : j ∈ G
    · rw [show m.val j = 0 from congrFun (LinearMap.mem_ker.mp hm) ⟨j,hj⟩,zero_mul]
    rw [hg j hj,mul_zero]
  exact (Submodule.finrank_mono inc).trans (small _ m.property (fun e => mn (Subtype.ext e)))



theorem short_two (dm : finrank K M = 4) (one : (1 : I → K) ∈ M)
    (small : VeryShort M N)
    (growth : finrank K N ≤ finrank K (conductor N M) + 2) :
    finrank K (conductor N M) ≤ 2 := by
  classical
  let D := conductor N M
  let E := M * D
  have sub : E ≤ N := mul_conductor_le _ _
  have cap : finrank K E ≤ finrank K D + 2 := (Submodule.finrank_mono sub).trans growth
  have le : D ≤ points M N := by
    rw [← (coordinateComponents_direct D).2]
    apply iSup_le
    rintro ⟨_,i,rfl⟩
    change coordinateSection K D (coordinateComponent D i) ≤ points M N
    unfold D
    rw [saturated_coordinateComponent_eq M N i]
    let G := coordinateComponent E i
    have rank : finrank K (coordinateRestriction M G).range ≤ 3 :=
      (saturated_component_restriction_finrank_le M N one i).trans
        (by change finrank K E - finrank K D + 1 ≤ 3;omega)
    have thin := section_single M N dm small E sub G rank
    intro x hx
    by_cases zero : x = 0
    · rw [zero];exact Submodule.zero_mem _
    obtain ⟨xd,supp⟩ := mem_coordinateSection.mp hx
    have xe : x ∈ E := le_mul_of_one_mem M D one xd
    have xg : x ∈ coordinateSection K E G := mem_coordinateSection.mpr ⟨xe,supp⟩
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr xg) (thin.trans_eq (finrank_span_singleton zero).symm)
    apply Submodule.subset_span
    refine ⟨sub xe,zero,?_⟩
    intro m hm
    have mg : m*x ∈ coordinateSection K E G := by
      apply mem_coordinateSection.mpr
      exact ⟨Submodule.mul_mem_mul hm xd,fun j hj => by rw [Pi.mul_apply,supp j hj,mul_zero]⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge mg)
    exact ⟨c,hc.symm⟩
  have few : Short M N := fun m hm mn => (small m hm mn).trans (by decide)
  exact (Submodule.finrank_mono le).trans (points_small M N dm few)

theorem short_from_base (prep : Prepared a η) (L : Submodule K (I → K))
    (base : B0 a η ≤ L) (sub : N ≤ L) (near : finrank K L ≤ 13) :
    VeryShort (Rank344.M a η) N := by
  intro m hm mn
  have eq : (B0 a η ⊓ lost N m : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun y hy => (prep.hnz _ hm _ hy.1 hy.2.2).resolve_left mn
  have le : B0 a η ⊔ lost N m ≤ L := sup_le base (inf_le_left.trans sub)
  have low := Submodule.finrank_mono le
  have d := Submodule.finrank_sup_add_finrank_inf_eq (B0 a η) (lost N m)
  rw [eq,finrank_bot,b_dim _ _ prep.hη] at d
  omega

end
end High39.Last
