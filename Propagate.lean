module

public import MovedRow

@[expose] public section

/-! If the projected image of a full first test has rank at most
one, every row of the full test annihilates the second matrices
on its projected kernel. For rank one the normalizing row is
required to lie off that kernel. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

theorem in_projection (star : M3 a η J * Rank344.D a η = Rank344.E a η)
    (C : M4 K) (hc : C ∈ Rank344.Phys a η) : C ∈ physical a η J := by
  change a.toCoefficients.gamma C ∈ Rank344.E a η at hc
  change a.toCoefficients.gamma C ∈ M3 a η J * D3 a η J
  have sub : Rank344.D a η ≤ D3 a η J := by
    intro w hw
    apply mem_conductor.mpr
    intro m hm
    exact mem_conductor.mp hw _ (M_sub a η J hm)
  have le : M3 a η J * Rank344.D a η ≤ M3 a η J * D3 a η J :=
    Submodule.mul_le.mpr (fun _ hm _ hd => Submodule.mul_mem_mul hm (sub hd))
  exact le (star.ge hc)

omit [Fintype I] in
theorem find_move (X : Chart K) (low : finrank K X.vecMulLinear.range ≤ 1)
    (u₀ : P3 K) (off : X = 0 ∨ u₀ ᵥ* X ≠ 0) (u : P3 K) :
    ∃ v q : P3 K, v ᵥ* X = 0 ∧ u₀ ⬝ᵥ q = 0 ∧ u ⬝ᵥ q = 0 ∧ v ⬝ᵥ q ≠ 0 := by
  classical
  let F := Submodule.span K {u,u₀}
  have small : finrank K F ≤ 2 := by
    have hi := finrank_span_le_card (R := K) ({u,u₀} : Set (P3 K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
    have e := hi.trans (Set.ncard_insert_le u {u₀})
    rw [Set.ncard_singleton] at e
    exact e
  have dim := X.vecMulLinear.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at dim
  have out : ¬ X.vecMulLinear.ker ≤ F := by
    intro h
    have hk : 2 ≤ finrank K X.vecMulLinear.ker := by omega
    have e := Submodule.eq_of_le_of_finrank_le h (small.trans hk)
    rcases off with hz|hn
    · have zero : X.vecMulLinear.range = ⊥ := by rw [hz];simp
      rw [zero,finrank_bot] at dim
      have high : finrank K X.vecMulLinear.ker ≤ 2 := (Submodule.finrank_mono h).trans small
      omega
    · exact hn (LinearMap.mem_ker.mp
        (show u₀ ∈ X.vecMulLinear.ker from e.ge (Submodule.subset_span (by simp))))
  obtain ⟨v,hv,hno⟩ := Set.not_subset.mp out
  obtain ⟨φ,hφ,hk⟩ := Submodule.exists_le_ker_of_notMem hno
  let q := (dotProductEquiv K (Fin 3)).symm φ
  have read (z : P3 K) : z ⬝ᵥ q = φ z := (dotProduct_comm z q).trans
    (DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) z)
  refine ⟨v,q,hv,?_,?_,?_⟩
  · rw [read];exact hk (Submodule.subset_span (by simp))
  · rw [read];exact hk (Submodule.subset_span (by simp))
  · rwa [read]

theorem propagate [Infinite K] (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (hd : finrank K (D3 a η J) = 5)
    (hz : finrank K (Z3 a η J) = 3) (star : M3 a η J * Rank344.D a η = Rank344.E a η)
    (u₀ : P3 K) (h₀ : word a η J u₀ = 1)
    (C : M4 K) (hc : C ∈ Rank344.Phys a η)
    (low : finrank K (J*C).vecMulLinear.range ≤ 1)
    (off : J*C = 0 ∨ u₀ ᵥ* (J*C) ≠ 0)
    (u : P3 K) (hu : u ᵥ* (J*C) = 0) (x : V K) (z : Z3 a η J) :
    (x ᵥ* C) ᵥ* second a η J z u = 0 := by
  by_cases hx : x ∈ J.vecMulLinear.range
  · obtain ⟨v,rfl⟩ := hx
    have e := symmetry a η J fr.hη C (in_projection _ _ _ star C hc) z v u
    rw [vecMul_vecMul u J C,hu,zero_vecMul] at e
    exact e
  obtain ⟨v,q,hv,hq,h0,h1⟩ := find_move (J*C) low u₀ off u
  apply move_second a η J x q R fr hr hd hz star hx u₀ h₀ hq (x ᵥ* C) u _ z
  intro t _ he y
  let B := vecMulVec q x - t • J
  have e := symmetry a η B fr.hη C (in_projection _ _ _ he C hc) y v u
  have van (w : P3 K) (hw : w ᵥ* (J*C) = 0) :
      (w ᵥ* B) ᵥ* C = (w ⬝ᵥ q) • (x ᵥ* C) := by
    unfold B
    rw [pencil_row,sub_vecMul,smul_vecMul,smul_vecMul,vecMul_vecMul w J C,hw,smul_zero,sub_zero]
  rw [van v hv,van u hu,h0,zero_smul,zero_vecMul,smul_vecMul] at e
  exact (smul_eq_zero.mp e).resolve_left h1

end
end Square39
