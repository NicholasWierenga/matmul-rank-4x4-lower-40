module

public import FourRequired

@[expose] public section

/-! Tests supported on a zero set of a projected coefficient word
have their columns on a single line. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


variable (η : V K) (J : Chart K)

theorem small_core [Infinite K] (R : Test K) (fr : Frame a η J R)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (G : Set I) (x : I → K) (hx : x ∈ M3 a η J) (xn : x ≠ 0)
    (hz : ∀ i ∈ G, x i = 0) :
    finrank K (groupCore a G) ≤ 1 := by
  obtain ⟨u,rfl⟩ := hx
  have hu : u ≠ 0 := fun h => xn (by rw [h,map_zero])
  obtain ⟨_,cap⟩ := small_span a η J (rows_inj J R fr.hR) fr.hg G u hu hz
  have sub := core_le a η fr.hη G
  have small : finrank K (groupCore a G) ≤ 1 := by
    by_contra! high
    have dim := Submodule.finrank_mono sub
    have e := Submodule.eq_of_le_of_finrank_le sub (by omega)
    have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) (groupCore a G) := by
      intro i hi
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨y,rfl⟩
      rw [vecMulLinear_apply,vecMul_transpose]
      have hp : pts a η i ∈ groupCore a G := e.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
      exact fr.hgen G i hi hp y
    have gl : 1 ≤ finrank K (groupCore a G) := by omega
    have gh : finrank K (groupCore a G) ≤ 3 := by omega
    have bound := no_module a hn hr.le (groupCore a G) gl gh G cols
    have le := Submodule.finrank_mono
      (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (groupCore a G) le_rfl)
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
    exact bound.not_ge le
  exact small

theorem simple_in_core (G : Set I) (y s : V K) (sn : s ≠ 0)
    (h : ∀ i ∉ G, a.toCoefficients.gamma (vecMulVec y s) i = 0) : y ∈ groupCore a G := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  intro z
  have e : vecMulVec y s * vecMulVec x z = vecMulVec y z := by
    rw [vecMulVec_mul,vecMul_vecMulVec,dotProduct_comm,hx,one_smul]
  rw [← e]
  apply a.mul_mem_span_of_gamma_supported
  exact h

end
end Square39
