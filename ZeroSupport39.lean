module

public import Reduction39

@[expose] public section

/-! The full second coefficient code cannot have a nonzero word
supported on a zero set of m. Consequently a column line of output
matrices inside such a set costs at most three labels. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

variable {G : Set I}

theorem absent (prep : Prepared a η) (rn : r ≠ 0) (off : ∀ i ∈ G, words a η r i = 0) :
    a.rotate.rotate.toCoefficients.supportedTests G = ⊥ := by
  apply eq_bot_iff.mpr
  intro B hB
  have zero : words a η r * a.toCoefficients.beta B = 0 := by
    funext i
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases h : i ∈ G
    · rw [off i h,zero_mul]
    have e : a.toCoefficients.beta B i = 0 := (Coefficients.mem_supportedTests _ _ _).mp hB i h
    rw [e,mul_zero]
  have prod := congrArg (gammaOut a) zero
  change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) * a.toCoefficients.beta B) =
    gammaOut a 0 at prod
  rw [gammaOut_mul,map_zero,mul_vecMulVec] at prod
  have be := ((outerProduct_eq_zero_iff (B *ᵥ η) r).mp prod).resolve_right rn
  have base : a.toCoefficients.beta B ∈ B0 a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* B) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,be,dotProduct_zero]
  have mn : words a η r ≠ 0 := fun e =>
    rn (words_injective _ _ prep.hη (e.trans (map_zero _).symm))
  exact a.beta_injective (((prep.hnz _ (words_mem _ _ r) _ base zero).resolve_left mn).trans
    (map_zero _).symm)

theorem off_line [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (rn : r ≠ 0) (off : ∀ i ∈ G, words a η r i = 0)
    (L : Submodule K (V K)) (dim : finrank K L = 1)
    (cols : ∀ i ∈ G, (a.W i).transpose ∈ matricesInto (S:=Fin 4) L) :
    G.ncard ≤ 3 := by
  have h := external a.rotate.rotate L G cols dim (r:=32) Rank39.rectangular_three
  rw [absent prep rn off,finrank_bot,hr] at h
  omega

theorem off_plane [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (rn : r ≠ 0) (off : ∀ i ∈ G, words a η r i = 0)
    (L : Submodule K (V K)) (dim : finrank K L = 2)
    (cols : ∀ i ∈ G, (a.W i).transpose ∈ matricesInto (S:=Fin 4) L) :
    G.ncard ≤ 5 := by
  have h := external a.rotate.rotate L G cols dim (r:=26) at_two
  rw [absent prep rn off,finrank_bot,hr] at h
  omega

end
end Length39
