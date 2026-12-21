module

public import AmpleReady

@[expose] public section

/-! Every subspace of the projected second conductor of dimension
at least two grows by at least three. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38 Rank344
variable (η : V K) (J : Chart K)

theorem ample_growth [Infinite K] (R : Test K) (fr : Frame a η J R)
    (safe : safeAmple (pts a η) J) (D : Submodule K (I → K)) (hd : 2 ≤ finrank K D)
    (sub : M3 a η J * D ≤ B0 a η) :
    finrank K D + 3 ≤ finrank K (M3 a η J * D) := by
  have hi := word_injective a η J fr.hη (rows_inj J R fr.hR)
  have pos : D ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have h := ample_active a η J R fr D pos sub
  obtain ⟨A,hA,ha,off⟩ := safe _ h
  have hv (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ evaluatedAt a η J i := by
    rw [value,evaluatedAt,dotProduct_mulVec u J]
  have nze : ∀ m ∈ M3 a η J, ∀ y ∈ M3 a η J * D, m*y = 0 → m = 0 ∨ y = 0 :=
    fun _ hx _ hy => fr.hnz _ (M_sub a η J hx) _ (sub hy)
  have le : D ≤ M3 a η J * D := le_mul_of_one_mem _ _ fr.h1
  exact strict_second _ _ ha off _ hi hv fr.h1 D hd (fun _ h => hA h)
    (fun m hm y hy => nze m hm y (le hy)) nze

theorem common_limit [Infinite K] (R : Test K) (fr : Frame a η J R)
    (safe : safeAmple (pts a η) J) (hz : 2 ≤ finrank K (Z3 a η J))
    (L : Submodule K (V K)) (fixed : ∀ u, L ≤ blocked (family a η J) u) :
    finrank K (Z3 a η J) + 3 ≤ (4-finrank K L)*3 := by
  have cap := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η fr.hη L)
  change finrank K (smallCode a η L) ≤ (4-finrank K L)*3 at cap
  exact (ample_growth _ _ _ R fr safe _ hz (mul_conductor_le _ _)).trans
    ((Submodule.finrank_mono (covered a η J L fixed)).trans cap)

theorem common_small [Infinite K] (R : Test K) (fr : Frame a η J R)
    (safe : safeAmple (pts a η) J) (hz : 4 ≤ finrank K (Z3 a η J))
    (L : Submodule K (V K)) (fixed : ∀ u, L ≤ blocked (family a η J) u) :
    finrank K L ≤ 1 := by
  have h := common_limit a η J R fr safe (by omega) L fixed
  omega

end
end Square39
