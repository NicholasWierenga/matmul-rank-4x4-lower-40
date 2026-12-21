module

public import PlanePhysical

@[expose] public section

/-! Coordinates for a plane inside the projected three-space. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (u v : P3 K)

def joinRows : PlaneMatrix K := Matrix.of fun i j => ![(u ᵥ* J) j,(v ᵥ* J) j] i

omit [Fintype I] in
theorem join_eval (r : P2 K) :
    r ᵥ* joinRows J u v = (r 0 • u + r 1 • v) ᵥ* J := by
  rw [add_vecMul,smul_vecMul,smul_vecMul]
  funext i
  change r ⬝ᵥ (fun k => joinRows J u v k i) = _
  simp [joinRows,dotProduct,Fin.sum_univ_two]

omit [Fintype I] in
theorem join_inverse (R : Test K) (hR : J*R=1) (ind : Independent u v) :
    ∃ S : PlaneTest K, joinRows J u v * S = 1 := by
  let B := joinRows J u v
  have inj : Function.Injective B.vecMulLinear := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    change x ᵥ* joinRows J u v = 0 at h
    rw [join_eval] at h
    have e : x 0 • u + x 1 • v = 0 := rows_inj J R hR (h.trans (map_zero _).symm)
    have h0 : x 0 = 0 := by_contra fun hn => ind.combo _ _ (Or.inl hn) e
    have h1 : x 1 = 0 := by_contra fun hn => ind.combo _ _ (Or.inr hn) e
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have ht : B.mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change B.rank = _
    rw [matrix_rank_eq_finrank_rowRange,LinearMap.finrank_range_of_inj inj]
  obtain ⟨T,hT⟩ := B.mulVecLin.exists_rightInverse_of_surjective ht
  refine ⟨T.toMatrix',?_⟩
  ext i j
  have e := DFunLike.congr_fun hT (Pi.single j 1)
  change B *ᵥ T (Pi.single j 1) = Pi.single j 1 at e
  have z : (B*T.toMatrix') *ᵥ Pi.single j 1 = (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ Pi.single j 1 := by
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,e,one_mulVec]
  simpa using congrFun z i

theorem plane_range : PM a η (joinRows J u v) = M2 a η J u v := by
  have eval (r : P2 K) : planeWord a η (joinRows J u v) r =
      r 0 • word a η J u + r 1 • word a η J v := by
    rw [planeWord_spec,join_eval,← word_spec,map_add,map_smul,map_smul]
  apply le_antisymm
  · rintro _ ⟨r,rfl⟩
    rw [eval]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|e
    · exact ⟨![1,0],by rw [eval];simp⟩
    · rw [Set.mem_singleton_iff.mp e]
      exact ⟨![0,1],by rw [eval];simp⟩

theorem plane_product (R : Test K) (fr : Frame a η J R) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 15) :
    finrank K (M2 a η J u v * D2 a η J u v) ≤ 12 := by
  obtain ⟨S,hS⟩ := join_inverse _ _ _ R fr.hR ind
  have h := plane_physical a η _ fr.hη fr.hreg S hS fr.hnz (by rw [plane_range]; exact ha)
  unfold PE PD at h
  rwa [plane_range] at h

end
end Square39
