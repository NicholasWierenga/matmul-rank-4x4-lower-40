module

public import ComplementSize
public import PencilLabels

@[expose] public section

/-! A full-support first pencil grows by at least three under
projected multiplication. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


variable (η : V K) (J : Chart K) (R : Test K) (f : V K) [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38) (mx : Maximal a η)
variable (D : Submodule K (I → K)) (hd : finrank K D = 2)
variable (full : labelsGroup a {i | active D i} = ⊤)
variable (nz : ∀ x ∈ M3 a η J, ∀ y ∈ D, x*y = 0 → x = 0 ∨ y = 0)
variable (small : finrank K (M3 a η J * D) = 4)
include rd hr mx hd full nz small

theorem ample_pencil :
    ample (fun i : {i | active D i} => pts a η i.val) := by
  let G := {i | active D i}
  let p := fun i : G => pts a η i.val
  intro φ pn
  let Y := Submodule.span K (p '' {i | φ (p i) ≠ 0})
  by_contra! bad
  change finrank K Y < 3 at bad
  have proper : Y.map J.mulVecLin ≠ ⊤ := by
    intro e
    have h := Submodule.finrank_map_le J.mulVecLin Y
    rw [e,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at h
    omega
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  obtain ⟨ψ,hn,hs⟩ := Submodule.exists_le_ker_of_notMem hx
  let u := (dotProductEquiv K (Fin 3)).symm ψ
  have read (y : P3 K) : u ⬝ᵥ y = ψ y :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply ψ) y
  have un : u ≠ 0 := fun e => hn (by rw [← read,e,zero_dotProduct])
  have hi := word_injective a η J rd.core.hη (rows_inj J R rd.core.hR)
  have wn : word a η J u ≠ 0 := fun e => un (hi (e.trans (map_zero _).symm))
  have kill (i : I) (h : i ∈ G ∧ φ (pts a η i) ≠ 0) : word a η J u i = 0 := by
    have mem : pts a η i ∈ Y := Submodule.subset_span ⟨⟨i,h.1⟩,h.2,rfl⟩
    rw [value,← dotProduct_mulVec,read]
    exact hs (Submodule.mem_map_of_mem mem)
  have three := outside_three a η J R f rd hr mx G full φ pn
  obtain ⟨_,⟨i,ai,rfl⟩,_,⟨j,aj,rfl⟩,_,⟨k,ak,rfl⟩,ij,ik,jk⟩ := three_outside _ three
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj hi]
    simp [P3]
  exact at_most_two_labels _ D hm hd rd.core.h1 nz small _ ⟨u,rfl⟩ wn i j k
    ai.1 aj.1 ak.1 (kill _ ai) (kill _ aj) (kill _ ak) ij ik jk

theorem pencil_contradiction (safe : safeAmple (pts a η) J) : False := by
  have amp := ample_pencil a η J R f rd hr mx D hd full nz small
  obtain ⟨A,ha,_,off⟩ := safe _ amp
  have val (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ (J *ᵥ pts a η i) := by
    rw [value,← dotProduct_mulVec]
  exact conic_contradiction _ _ off _ (word_injective a η J rd.core.hη (rows_inj _ _ rd.core.hR))
    val D hd small (fun _ h => ha h) nz

end
end Five39
