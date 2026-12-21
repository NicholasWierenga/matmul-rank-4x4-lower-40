module

public import Basis334

@[expose] public section

/-! Coordinate choices attached to four distinct atoms. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)

structure LastFrame (t : Fin 4 → a.PhysicalAtom) where
  y : Fin 4 → S K
  biorthogonal : ∀ i j, (t i).last ⬝ᵥ y j = if i = j then 1 else 0
  expansion : ∀ x : S K, (∑ j, (x ⬝ᵥ y j) • (t j).last) = x

structure FirstFrame (t : Fin 4 → a.PhysicalAtom) where
  v : Fin 3 → P K
  regular : ∀ j, firstAt a (t j.castSucc) (v j) ≠ 0
  pair : ∀ j k : Fin 3, j ≠ k → firstAt a (t j.castSucc) (v k) = 0
  fourth : ∀ j, firstAt a (t 3) (v j) = 1

section
variable [IsAlgClosed K] (η : P K) (w : Window a η)
  (hz : finrank K (Z a η) = 4) (ht : Function.Injective (fun j => (t j).support))
include w hz ht

theorem last_total :
    (threeLast a (t 0) (t 1) (t 2)) ⊔ Submodule.span K {(t 3).last} = ⊤ := by
  have ne (i j : Fin 4) (h : i ≠ j) : (t i).support ≠ (t j).support := fun e => h (ht e)
  have out := last_four a η w hz (t 0) (t 1) (t 2) (t 3)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
  apply Submodule.eq_top_of_finrank_eq
  rw [Submodule.finrank_sup_span_singleton out,dim_three a η w hz (t 0) (t 1) (t 2)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))]
  simp

theorem last_frame : Nonempty (LastFrame a t) := by
  let T := Fintype.linearCombination K (fun j => (t j).last)
  have basis (i : Fin 4) : T (Pi.single i 1) = (t i).last := by
    simp [T,Fintype.linearCombination_apply,Pi.single_apply]
  have sub (i : Fin 4) : Submodule.span K {(t i).last} ≤ T.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,basis i⟩
  have sur : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← last_total a t η w hz ht]
    exact sup_le (sup_le (sup_le (sub 0) (sub 1)) (sub 2)) (sub 3)
  let e : S K ≃ₗ[K] S K := LinearEquiv.ofBijective T
    ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  let y := fun j => (dotProductEquiv K (Fin 4)).symm
    ((LinearMap.proj j).comp e.symm.toLinearMap)
  have eval (x : S K) (j : Fin 4) : x ⬝ᵥ y j = e.symm x j :=
    (dotProduct_comm _ _).trans (DFunLike.congr_fun
      ((dotProductEquiv K (Fin 4)).apply_symm_apply ((LinearMap.proj j).comp e.symm.toLinearMap)) x)
  refine ⟨y,?_,?_⟩
  · intro i j
    rw [eval,← basis]
    change e.symm (e (Pi.single i 1)) j = _
    rw [LinearEquiv.symm_apply_apply]
    simp [Pi.single_apply,eq_comm]
  intro x
  simp_rw [eval]
  rw [← Fintype.linearCombination_apply]
  exact e.apply_symm_apply _

theorem first_axis (r s k : Fin 4) (rs : r ≠ s) (rk : r ≠ k) (sk : s ≠ k)
    (r3 : r ≠ 3) (s3 : s ≠ 3) :
    ∃ u, firstAt a (t k) u ≠ 0 ∧ firstAt a (t r) u = 0 ∧
      firstAt a (t s) u = 0 ∧ firstAt a (t 3) u = 1 := by
  have ne (i j : Fin 4) (h : i ≠ j) : (t i).support ≠ (t j).support := fun e => h (ht e)
  obtain ⟨u,un,ur,us⟩ := joint_zero a (t r) (t s)
  have uk := first_triple a η w hz _ _ _ (ne _ _ rs) (ne _ _ rk) (ne _ _ sk) u un ur us
  have u3 := first_triple a η w hz _ _ _ (ne _ _ rs) (ne _ _ r3) (ne _ _ s3) u un ur us
  refine ⟨(firstAt a (t 3) u)⁻¹ • u,?_,?_,?_,?_⟩
  · rw [map_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero u3) uk
  · rw [map_smul,ur,smul_zero]
  · rw [map_smul,us,smul_zero]
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ u3]

theorem first_frame : Nonempty (FirstFrame a t) := by
  obtain ⟨x,x0,x1,x2,x3⟩ := first_axis a t η w hz ht 1 2 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y,y1,y0,y2,y3⟩ := first_axis a t η w hz ht 0 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,z2,z0,z1,z3⟩ := first_axis a t η w hz ht 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨![x,y,z],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact x0
    · exact y1
    · exact z2
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact x1 | exact x2 | exact y0 | exact y2 | exact z0 | exact z1
  intro i
  fin_cases i
  · exact x3
  · exact y3
  · exact z3

end
end
end Rank334

#print axioms Rank334.first_frame
#print axioms Rank334.last_frame
