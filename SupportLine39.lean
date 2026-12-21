module

public import Decomposable39

@[expose] public section

/-! A support of at most seven indices accommodates at most
a one-dimensional space of single-factor inputs. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem support_line (a : Square K I) (G : Set I) (few : G.ncard ≤ 7)
    (U : Submodule K (M4 K)) (all : ∀ C ∈ U, ∀ i ∉ G, a.toCoefficients.gamma C i = 0) :
    finrank K U ≤ 1 := by
  let L := groupCore a G
  have small : finrank K L ≤ 1 := by
    have le := Submodule.finrank_mono
      (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) L le_rfl)
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
    have hi := le.trans ((a.finrank_span_coefficients_le_ncard G).trans few)
    omega
  have line : ∃ p : V K, p ≠ 0 ∧ L ≤ Submodule.span K {p} := by
    by_cases h : L = ⊥
    · obtain ⟨p,pn⟩ := exists_ne (0 : V K)
      exact ⟨p,pn,by rw [h];exact bot_le⟩
    obtain ⟨p,hp,pn⟩ := (Submodule.ne_bot_iff _).mp h
    exact ⟨p,pn,(Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hp)
      (small.trans_eq (finrank_span_singleton pn).symm)).ge⟩
  obtain ⟨p,pn,le⟩ := line
  let T := a.toCoefficients.supportedTestParameters p G
  have dim : finrank K T ≤ 1 := by
    have h := (a.testParameter_mass_le_card p pn G).trans few
    rw [Fintype.card_fin] at h
    unfold T
    omega
  have sub : U ≤ T.map (vecMulVecBilin K K p) := by
    intro C hC
    have fixed : C ∈ fixedColumnSpace (Q:=Fin 4) p := by
      apply (transpose_mem_matricesInto_span_iff p C).mp
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨x,rfl⟩
      rw [vecMulLinear_apply,vecMul_transpose]
      apply le
      intro y
      rw [← Matrix.mul_vecMulVec]
      exact a.mul_mem_span_of_gamma_supported G C (all C hC) _
    obtain ⟨b,rfl⟩ := fixed
    exact ⟨b,(Coefficients.mem_supportedTestParameters _ _ _ _).mpr (all _ hC),rfl⟩
  exact (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans dim)

end
end Length39
