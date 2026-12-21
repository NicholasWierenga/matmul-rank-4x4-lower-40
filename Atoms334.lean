module

public import Cases334
public import MMRank.InvariantPhysicalAtoms
public import MMRank.ComponentStability
public import MMRank.ConductorComponentWords

@[expose] public section

/-! Turn invariant conductor sections into disjoint physical atoms
using the sharp support estimate for the format (3,3,4). -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)
variable [Infinite K]

theorem line_max (w : Window a η) (L : Submodule K (P K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 3) L)
    (hL : finrank K L = 1) :
    G.ncard ≤ 3 ∧ finrank K (a.toCoefficients.supportedTests G) ≤ 1 := by
  have he := line_budget a L G hG hL
  have hi := a.supportedTests_internal_budget_of_hyperplane G η w.nonzero w.one
  have ht := a.supportedTests_capacity L G hG
  rw [Fintype.card_fin] at hi
  rw [hL] at ht
  rw [w.length] at he
  omega

theorem atom_of_point (w : Window a η) (C : Matrix (Fin 3) (Fin 4) K)
    (hp : IsPointWord (M a η) (a.toCoefficients.gamma C)) :
    ∃ t : a.PhysicalAtom, t.test = C := by
  obtain ⟨p,b,pn,bn,eq,_⟩ := a.pointWord_test_factors η w.nonzero w.one C hp
  let y := a.toCoefficients.gamma C
  let d : D a η := ⟨y,hp.mem_conductor ⟨C,rfl⟩⟩
  let G := {i | y i ≠ 0}
  obtain ⟨L,hl,cols,_⟩ := a.conductor_support_stationary_columns η w.nonzero w.gen d
  have span : (M a η).map (LinearMap.mulRight K y) = Submodule.span K {y} := by
    apply le_antisymm
    · rintro _ ⟨m,hm,rfl⟩
      obtain ⟨c,hc⟩ := hp.2 m hm
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1,w.one,one_mul _⟩
  change finrank K L = finrank K ((M a η).map (LinearMap.mulRight K y)) at hl
  rw [span,finrank_span_singleton hp.1] at hl
  have low := a.card_le_of_gamma_supported_outer G p pn b bn (by
    intro i hi
    rw [← eq]
    exact not_ne_iff.mp hi)
  have high := (line_max a η w L G cols hl).1
  have count : G.ncard = Fintype.card (Fin 3) := le_antisymm high low
  refine ⟨⟨p,b,pn,bn,?_⟩,eq.symm⟩
  rw [← eq]
  exact count

theorem invariant_atoms (w : Window a η)
    (L : Submodule K (I → K)) (hL : L ≤ a.toCoefficients.gamma.range)
    (hstable : M a η * L = L) (n : ℕ) (hn : n ≤ finrank K L) :
    ∃ t : Fin n → a.PhysicalAtom, Function.Injective (fun j => (t j).support) ∧
      ∀ j, a.toCoefficients.gamma (t j).test ∈ L := by
  obtain ⟨f,hf,hi⟩ := exists_linearIndependent_pointWords_of_invariant _ L w.one hstable n hn
  have ha (j) : ∃ t : a.PhysicalAtom, a.toCoefficients.gamma t.test = f j := by
    obtain ⟨C,hC⟩ := hL (hf j).1
    obtain ⟨t,ht⟩ := atom_of_point a η w C (by simpa only [hC] using (hf j).2)
    exact ⟨t,by rw [ht,hC]⟩
  choose t ht using ha
  refine ⟨t,?_,fun j => (ht j).symm ▸ (hf j).1⟩
  intro j k he
  change (t j).support = (t k).support at he
  have hnz : f j ≠ 0 := hi.ne_zero j
  obtain ⟨i,hfi⟩ : ∃ i, f j i ≠ 0 := by simpa [funext_iff] using hnz
  have hj : i ∈ (t j).support := by change a.toCoefficients.gamma (t j).test i ≠ 0; rwa [ht]
  obtain ⟨c,_,htest⟩ := (t j).test_smul_of_common_index (t k) hj (by rwa [← he])
  have hwords : f k = c • f j := by rw [← ht k,htest,map_smul,ht]
  exact (hi.eq_of_smul_apply_eq_smul_apply 1 c k j one_ne_zero (by simpa using hwords)).symm

theorem zero_growth_atoms (w : Window a η) (eq : finrank K (E a η) = finrank K (D a η)) :
    ∃ t : Fin (finrank K (E a η)) → a.PhysicalAtom,
      Function.Injective (fun j => (t j).support) ∧
      ∀ j, a.toCoefficients.gamma (t j).test ∈ D a η := by
  have e : D a η = E a η :=
    Submodule.eq_of_le_of_finrank_le (le_mul_of_one_mem _ _ w.one) eq.le
  exact invariant_atoms a η w (D a η) (conductor_le_of_one_mem _ _ w.one) e.symm _ eq.le

end
end Rank334

#print axioms Rank334.zero_growth_atoms
