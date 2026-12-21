module

public import SupportLabels
public import FullEvaluation

@[expose] public section

/-! When the full first-conductor dimensions are 3 and 6, projection
retains the entire product space. An evaluation on the projected
coefficient space must then be onto. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (R : Test K) (f : V K)

variable (rd : Rank38.Ready a η J R f) (hr : Fintype.card I = 38)
include rd hr

theorem full_support [Infinite K] (d3 : finrank K (Rank344.D a η) = 3) :
    finrank K (Submodule.span K (a.U '' {i | active (Rank344.D a η) i})) = 16 := by
  have no := full_nozero38 a rd.nonzero η rd.core.hη (M_sub a η J rd.core.h1) rd.core.hgen hr.le
  have hn : Rank344.D a η ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨w,hw,h0⟩ := (Rank344.D a η).ne_bot_iff.mp hn
  have hi : Function.Injective ((LinearMap.mulRight K w).domRestrict (Rank344.M a η)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro m he
    exact Subtype.ext ((no _ m.property _ hw he).resolve_right h0)
  have size : finrank K (Rank344.M a η) = 4 := by
    have hf := hyper_dim η rd.core.hη
    rw [Rank344.M,a.finrank_alphaOn,Fintype.card_fin]
    omega
  let G := {i | w i ≠ 0}
  have he := a.finrank_conductor_support_span η rd.core.hη rd.core.hgen ⟨w,hw⟩
  change finrank K (Submodule.span K (a.U '' G)) =
    Fintype.card (Fin 4) * finrank K ((Rank344.M a η).map (LinearMap.mulRight K w)) at he
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi,size,Fintype.card_fin] at he
  have sub : G ⊆ {i | active (Rank344.D a η) i} := fun i h => ⟨w,hw,h⟩
  have hle := Submodule.finrank_mono (Submodule.span_mono
    (Set.image_mono (f := a.U) sub) (R := K))
  refine le_antisymm ?_ (he.ge.trans hle)
  exact (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_matrix])

theorem projected_star [IsAlgClosed K] (d3 : finrank K (Rank344.D a η) = 3)
    (e6 : finrank K (Rank344.E a η) = 6) :
    M3 a η J * Rank344.D a η = Rank344.E a η := by
  have fr := rd.core
  have sub : M3 a η J * Rank344.D a η ≤ Rank344.E a η :=
    Submodule.mul_le.mpr (fun _ hm _ hd => Submodule.mul_mem_mul (M_sub a η J hm) hd)
  have no := full_nozero38 a rd.nonzero η fr.hη (M_sub a η J fr.h1) fr.hgen hr.le
  have nz : ∀ m ∈ M3 a η J, ∀ w ∈ Rank344.D a η, m*w = 0 → m = 0 ∨ w = 0 :=
    fun _ hm => no _ (M_sub a η J hm)
  have inj := word_injective a η J fr.hη (rows_inj J R fr.hR)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj inj]
    simp [P3]
  apply Submodule.eq_of_le_of_finrank_le sub
  by_contra! small
  have hlow := coordinate_product_growth_of_noZeroDivisors _ _
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (M3 a η J)))
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (Rank344.D a η))) nz
  have eq : finrank K (M3 a η J * Rank344.D a η) = finrank K (Rank344.D a η) + 2 := by omega
  let G := {i | active (Rank344.D a η) i}
  obtain ⟨A,hA,ha,off⟩ := rd.test G (full_overlap a η J rd.nonzero R fr hr d3 e6)
  have labels := full_labels a η J R f rd hr G (full_support a η J R f rd hr d3)
  have enough : finrank K (Rank344.D a η) + 4 ≤ (evalLabel a η J '' G).ncard := by omega
  obtain ⟨N,le,two,four,live⟩ := shorten _ hm fr.h1 (evalLabel a η J)
    (fun i j h => funext fun m => h _ m.property) A ha (Rank344.D a η)
    (by omega) nz eq (fun _ h => hA h) enough
  have val (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ (J *ᵥ pts a η i) := by
    rw [value,← dotProduct_mulVec]
  exact conic_contradiction _ _ off _ inj val _ two four live
    (fun m hm d hd => nz m hm d (le hd))

theorem row_surjective [IsAlgClosed K] (d3 : finrank K (Rank344.D a η) = 3)
    (e6 : finrank K (Rank344.E a η) = 6) :
    ∃ u : P3 K, u ≠ 0 ∧ Function.Surjective (Rank38.evalH a η J u) := by
  obtain ⟨u,hu,onto⟩ := Full.some_row a η J R rd.core hr e6
  have sub : Rank344.D a η ≤ D3 a η J := by
    intro w hw
    apply mem_conductor.mpr
    intro m hm
    exact mem_conductor.mp hw _ (M_sub a η J hm)
  have le : Rank344.E a η ≤ M3 a η J * D3 a η J := by
    rw [← projected_star a η J R f rd hr d3 e6]
    exact Submodule.mul_le.mpr (fun _ hm _ hd => Submodule.mul_mem_mul hm (sub hd))
  refine ⟨u,hu,?_⟩
  intro y
  obtain ⟨C,hC⟩ := onto y
  have cp : J*C.val ∈ projected a η J := ⟨C.val,le C.property,rfl⟩
  refine ⟨⟨_,cp⟩,?_⟩
  change u ᵥ* (J*C.val) = y
  rw [← vecMul_vecMul]
  exact hC

end
end Square39
