module

public import LocalLift

@[expose] public section

/-! At every nonzero center of the parameter plane, the lifted
three-space and the full conductor give four independent words.
Multiplication by every nonzero incident input is injective there. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)


abbrev spanAt (f : V K) := fullZ a η ⊔ (B.lift f).range

theorem span_size (one : finrank K (fullZ a η) = 1) (f : V K) (hf : f ∈ B.P) (fn : f ≠ 0) :
    finrank K (B.spanAt f) = 4 := by
  have hi : Function.Injective (B.lift f) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro k hk
    exact B.lift_zero _ hf fn k (by rw [hk];exact Submodule.zero_mem _)
  have disj : fullZ a η ⊓ (B.lift f).range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨hw,⟨k,rfl⟩⟩
    rw [B.lift_zero f hf fn k hw,map_zero]
    exact Submodule.zero_mem _
  have d := Submodule.finrank_sup_add_finrank_inf_eq (fullZ a η) (B.lift f).range
  rw [disj,finrank_bot,one,LinearMap.finrank_range_of_inj hi,B.dim] at d
  exact d

theorem span_le (f : V K) (hf : f ∈ B.P) :
    B.spanAt f ≤ atZ a η f := by
  apply sup_le (to_atZ a η f)
  rintro _ ⟨k,rfl⟩
  exact B.at_center f hf k

theorem block_faithful (prep : Prepared a η) (f : V K) (hf : f ∈ B.P)
    (u : V K) (un : u ≠ 0) (hu : f ⬝ᵥ u = 0) (w : I → K) (hw : w ∈ atZ a η f)
    (zero : block a η w u = 0) : w = 0 := by
  have eq := block_beta _ _ hw hu
  rw [zero,map_zero] at eq
  have mem := (atZ_iff _ _ _ _).mp hw B.r (B.at_r f hf)
  have kill : words a η u * (words a η B.r * w) = 0 :=
    by rw [mul_left_comm,← eq,mul_zero]
  have nz := words_injective a η prep.hη
  have mn : words a η u ≠ 0 := fun e => un (nz (e.trans (map_zero _).symm))
  have h := (prep.hnz _ (words_mem a η u) _ mem kill).resolve_left mn
  funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_left (B.unit i)

end Incidence
end
end Moving39
