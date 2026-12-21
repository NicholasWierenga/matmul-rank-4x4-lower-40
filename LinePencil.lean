module

public import PencilGrowth

@[expose] public section

/-! No two-dimensional subspace of the projected first conductor
can have all physical rows in one fixed line. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (R : Test K) (f : V K)

theorem word_line (D : Submodule K (I → K)) (L : Submodule K (V K))
    (dim : finrank K L = 1)
    (eq : M3 a η J * D = (matricesInto (S:=Fin 4) L).map a.toCoefficients.gamma) :
    labelsGroup a {i | active D i} = ⊤ := by
  let G := {i | active D i}
  obtain ⟨l,hl,ln⟩ := L.ne_bot_iff.mp (by intro h; rw [h,finrank_bot] at dim;omega)
  have core (p : V K) : p ∈ groupCore a G := by
    apply simple_in_core a G p l ln
    intro i hi
    have le : M3 a η J * D ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x _ y hy
      change x i * y i = 0
      rw [show y i = 0 from by_contra (fun h => hi ⟨y,hy,h⟩),mul_zero]
    have mem : vecMulVec p l ∈ matricesInto (S:=Fin 4) L := by
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨r,rfl⟩
      rw [vecMulLinear_apply,vecMul_vecMulVec]
      exact L.smul_mem _ hl
    exact le (eq.ge ⟨_,mem,rfl⟩)
  apply top_unique
  intro T hT
  clear hT
  induction T using Matrix.induction_on with
  | h_add X Y hx hy => exact Submodule.add_mem _ hx hy
  | h_std_basis i j c =>
    have h : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
    rw [h,Matrix.single_eq_single_vecMulVec_single]
    exact Submodule.smul_mem _ c (core _ _)

theorem no_line_pencil [IsAlgClosed K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (mx : Maximal a η) (safe : safeAmple (pts a η) J)
    (L : Submodule K (V K)) (dl : finrank K L = 1)
    (N : Submodule K (I → K)) (sub : N ≤ D3 a η J) (dn : 2 ≤ finrank K N)
    (prod : M3 a η J * N ≤ (matricesInto (S:=Fin 4) L).map a.toCoefficients.gamma) : False := by
  have fr := rd.core
  have hi := rows_inj J R fr.hR
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη hi)]
    simp [P3]
  have nz := fun m (mm : m ∈ M3 a η J) w (hw : w ∈ N) =>
    projected_nozero38 a η J rd.nonzero fr.hη fr.hgen hi fr.hg fr.h1 hr.le m mm w (sub hw)
  have lower := coordinate_product_growth_of_noZeroDivisors (M3 a η J) N
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) nz
  have cap := Submodule.finrank_map_le a.toCoefficients.gamma (matricesInto (S:=Fin 4) L)
  rw [finrank_matricesInto,dl,Fintype.card_fin] at cap
  have upper := (Submodule.finrank_mono prod).trans cap
  have eq := Submodule.eq_of_le_of_finrank_le prod (by omega)
  have full := word_line _ _ _ _ _ dl eq
  exact pencil_contradiction _ _ _ _ _ rd hr mx N (by omega) full nz (by omega) safe

end
end Five39
