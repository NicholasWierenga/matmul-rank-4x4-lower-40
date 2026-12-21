module

public import FourAtoms334
public import MMRank.PhysicalAtomTransport

@[expose] public section

/-! The three labels of an atom exhaust its first evaluation
direction, even among labels whose first matrix is not simple. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem supported_columns (t : a.PhysicalAtom) (i : I) (hi : i ∈ t.support) :
    (a.U i).transpose ∈ matricesInto (S := Fin 3) (Submodule.span K {t.first}) := by
  obtain ⟨x,hx⟩ := t.U_mem hi
  change vecMulVec t.first x = a.U i at hx
  rw [← hx]
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨y,rfl⟩
  rw [Matrix.vecMulLinear_apply,vecMul_transpose,vecMulVec_mulVec]
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x ⬝ᵥ y,?_⟩
  funext j
  exact mul_comm _ _

theorem support_iff [Infinite K] (w : Window a η) (t : a.PhysicalAtom) (i : I) :
    i ∈ t.support ↔ a.U i *ᵥ η ∈ Submodule.span K {t.first} := by
  have unit := t.first_ne_zero
  let L := Submodule.span K {t.first}
  have dim : finrank K L = 1 := finrank_span_singleton unit
  constructor
  · intro hi
    have incl := supported_columns a t i hi
    rw [← vecMul_transpose]
    exact (mem_matricesInto _ _).mp incl ⟨η,rfl⟩
  intro h
  by_contra hn
  let G := insert i t.support
  have card : G.ncard = 4 := by
    rw [show G = insert i t.support from rfl,Set.ncard_insert_of_notMem hn,
      show t.support.ncard = 3 from t.card_support]
  let Y := Submodule.span K (a.U '' G)
  let R := matrixColumnCore Y
  have le : L ≤ R := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    intro x
    apply a.fixedColumnSpace_le_span_of_gamma_supported G t.first t.last t.last_ne_zero
      (fun j hj => not_ne_iff.mp (fun h' => hj (Set.mem_insert_of_mem i h')))
    exact ⟨x,rfl⟩
  have cap : finrank K R ≤ 1 := by
    have sub := matricesColumns_le_of_le_core Y R le_rfl
    have lo := Submodule.finrank_mono sub
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at lo
    have hi : finrank K Y ≤ 4 := (a.finrank_span_coefficients_le_ncard G).trans_eq card
    omega
  have eq := Submodule.eq_of_le_of_finrank_le le (cap.trans_eq dim.symm)
  have every : ∀ j ∈ G, (a.U j).transpose ∈ matricesInto (S := Fin 3) L := by
    intro j hj
    rcases Set.mem_insert_iff.mp hj with e | ht
    · subst j
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨x,rfl⟩
      rw [Matrix.vecMulLinear_apply,vecMul_transpose,eq]
      exact w.gen G i (Set.mem_insert _ _) (le h) x
    exact supported_columns a t j ht
  have bound := (line_max a η w L G every dim).1
  omega

theorem distinct_first [Infinite K] (w : Window a η) (t s : a.PhysicalAtom)
    (ne : t.support ≠ s.support) : t.first ∉ Submodule.span K {s.first} := by
  intro hm
  have le := (Submodule.span_singleton_le_iff_mem _ _).mpr hm
  have sub : t.support ⊆ s.support := fun i hi =>
    (support_iff a η w s i).mpr (le ((support_iff a η w t i).mp hi))
  exact ne (Set.eq_of_subset_of_ncard_le sub
    (show s.support.ncard ≤ t.support.ncard from s.card_support.le.trans t.card_support.ge))

theorem atom_joint (w : Window a η) (t : a.PhysicalAtom) :
    rowLinearEquiv t.test ∈ jointSymmetrizer (a.secondConductorIntoFamily η) := by
  apply H_sym a η w.nonzero
  exact ⟨t.test,point_mem a η w.one _ (t.isPointWord η w.nonzero w.one),rfl⟩

def firstAt (t : a.PhysicalAtom) : Form3 K := (dotProductBilin K K).flip t.first

theorem first_onto (t : a.PhysicalAtom) : ∃ u, firstAt a t u = 1 :=
  exists_dotProduct_eq_one _ t.first_ne_zero

def atomWord (t : a.PhysicalAtom) : Z a η →ₗ[K] coordinateHyperplane η :=
  (LinearMap.applyₗ t.last).comp
    ((LinearMap.applyₗ (first_onto a t).choose).comp (a.secondConductorIntoFamily η))

theorem atom_rule (w : Window a η) (t : a.PhysicalAtom) (z : Z a η) (u : P K) :
    a.secondConductorIntoFamily η z u t.last = firstAt a t u • atomWord a η t z := by
  let v := (first_onto a t).choose
  have hv : v ⬝ᵥ t.first = 1 := (first_onto a t).choose_spec
  have h := atom_joint a η w t z u v
  rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,
    ExactAlgorithm.PhysicalAtom.test,vecMul_vecMulVec,vecMul_vecMulVec,hv,one_smul,map_smul] at h
  exact h

end
end Rank334

#print axioms Rank334.distinct_first
#print axioms Rank334.atom_rule
