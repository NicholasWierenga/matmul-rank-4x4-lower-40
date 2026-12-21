module

public import GrowthFour
public import MMRank.ConnectivityCost

@[expose] public section

/-! In a code where each nonzero multiplier kills at most two
dimensions, at most two independent point words can occur. -/
namespace High39
open Module MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (M N : Submodule K (I → K))

abbrev lost (m : I → K) := N ⊓ (LinearMap.mulLeft K m).ker
def Short : Prop := ∀ m ∈ M, m ≠ 0 → finrank K (lost N m) ≤ 2

theorem short_of_near (B : Submodule K (I → K)) (bn : B ≤ N)
    (size : finrank K N ≤ finrank K B + 2)
    (nz : ∀ m ∈ M, ∀ y ∈ B, m*y = 0 → m = 0 ∨ y = 0) : Short M N := by
  intro m hm mn
  have eq : (B ⊓ lost N m : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun y hy => (nz _ hm _ hy.1 hy.2.2).resolve_left mn
  have sub : B ⊔ lost N m ≤ N := sup_le bn inf_le_left
  have low := Submodule.finrank_mono sub
  have d := Submodule.finrank_sup_add_finrank_inf_eq B (lost N m)
  rw [eq,finrank_bot] at d
  omega

abbrev points := Submodule.span K {w | w ∈ N ∧ IsPointWord M w}

theorem points_small (dm : finrank K M = 4) (small : Short M N) :
    finrank K (points M N) ≤ 2 := by
  by_contra! big
  have h := Submodule.exists_fun_fin_finrank_span_eq K {w | w ∈ N ∧ IsPointWord M w}
  obtain ⟨u,hu,_,hi⟩ := h
  let w := u ∘ Fin.castLE (show 3 ≤ finrank K (points M N) from big)
  have ind : LinearIndependent K w := hi.comp _ (Fin.castLE_injective _)
  have live (j : Fin 3) : (w j) ∈ N ∧ IsPointWord M (w j) := hu _
  have ex (j : Fin 3) : ∃ i, w j i ≠ 0 := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp (live j).2.1
    exact ⟨i,h⟩
  choose i act using ex
  let T : M →ₗ[K] (Fin 3 → K) := LinearMap.pi fun j => coordinateEval M (i j)
  have ne : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [dm])
  obtain ⟨m,hm,mn⟩ := T.ker.ne_bot_iff.mp ne
  have sub : Submodule.span K (Set.range w) ≤ lost N m.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨(live j).1,?_⟩
    change m.val * w j = 0
    obtain ⟨c,hc⟩ := (live j).2.2 _ m.property
    have ez : m.val (i j) * w j (i j) = c * w j (i j) := congrFun hc (i j)
    have h0 : m.val (i j) = 0 := congrFun (LinearMap.mem_ker.mp hm) j
    rw [h0,zero_mul] at ez
    rw [hc,(mul_eq_zero.mp ez.symm).resolve_right (act j),zero_smul]
  have bad := (Submodule.finrank_mono sub).trans
    (small m.val m.property (fun e => mn (Subtype.ext e)))
  rw [finrank_span_eq_card ind,Fintype.card_fin] at bad
  omega

theorem section_small (dm : finrank K M = 4) (small : Short M N)
    (E : Submodule K (I → K)) (sub : E ≤ N)
    (G : Set I) (dg : finrank K (coordinateRestriction M G).range ≤ 3) :
    finrank K (coordinateSection K E G) ≤ 2 := by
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

end
end High39
