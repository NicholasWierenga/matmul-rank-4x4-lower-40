module

public import MatchTwo39

@[expose] public section

/-! The full second tests project into any space containing
the base if its projection has dimension at most two, or
if the block has at most three labels. -/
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

theorem projection_size (G : Set I) : finrank K (coordinateProjection K G).range ≤ G.ncard := by
  let D := (coordinateProjection K G).range
  let T := coordinateRestriction D G
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨_,⟨y,rfl⟩⟩ h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ G
    · exact congrFun h ⟨i,hi⟩
    change coordinateProjection K G y i = 0
    simp [hi]
  have d := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at d
  exact d

theorem project_beta (tr : Triples a η) (base : B0 a η ≤ L) (G : Set I)
    (small : finrank K (L.map (coordinateProjection K G)) ≤ 2 ∨ G.ncard ≤ 3)
    (B : M4 K) : coordinateProjection K G (a.toCoefficients.beta B) ∈ L.map (coordinateProjection K G) := by
  let P := coordinateProjection K G
  by_cases dim : finrank K (L.map P) ≤ 2
  · have cap : finrank K ((B0 a η).map P) ≤ 2 := (Submodule.finrank_mono
      (Submodule.map_mono base)).trans dim
    exact (Submodule.map_mono base) (match_two cap (triple_projection tr G B))
  have bound := small.resolve_left dim
  have eq := Submodule.eq_of_le_of_finrank_le (show L.map P ≤ P.range from
    fun _ h => by obtain ⟨y,_,rfl⟩ := h;exact ⟨_,rfl⟩)
    ((projection_size (K:=K) G).trans (bound.trans (Nat.lt_of_not_ge dim)))
  exact eq.ge ⟨_,rfl⟩

theorem window_cap (sub : E ≤ L) (near : finrank K L ≤ finrank K E + 1)
    (T : (I → K) →ₗ[K] (I → K)) :
    finrank K (L.map T) ≤ finrank K (E.map T) + 1 := by
  have same := count_kernel T L
  have other := count_kernel T E
  have le := Submodule.finrank_mono (inf_le_inf_right T.ker sub)
  omega

end
end Length39
