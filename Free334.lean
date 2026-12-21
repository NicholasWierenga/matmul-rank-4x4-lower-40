module

public import Direction334
public import Plane334

@[expose] public section

/-! At z=4 the atom directions are in general position. This part
rules out common annihilators without an e≥5 hypothesis. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem zero_growth_four (w : Window a η) (hz : finrank K (Z a η) = 4) :
    D a η = E a η := by
  have h := cases a η w
  have d := w.de
  have ht : finrank K (E a η) ≤ finrank K (D a η) := by
    by_contra! e
    exact no_four_growth a η w (live a η w) hz (by omega)
  exact Submodule.eq_of_le_of_finrank_le (le_mul_of_one_mem _ _ w.one) ht

theorem last_outside (w : Window a η) (hz : finrank K (Z a η) = 4)
    (b : S K) (bn : b ≠ 0) :
    ∃ t : a.PhysicalAtom, t.last ∉ Submodule.span K {b} := by
  by_contra! all
  let L := Submodule.span K {b}
  let T := matricesInto (S := Fin 3) L
  have sub : Phys a η ≤ T := by
    apply invariant_phys_le a η w.one (zero_growth_four a η w hz).symm
    intro C hc
    obtain ⟨t,rfl⟩ := atom_of_point a η w C hc
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [Matrix.vecMulLinear_apply,ExactAlgorithm.PhysicalAtom.test,vecMul_vecMulVec]
    exact L.smul_mem _ (all t)
  have bound := Submodule.finrank_mono sub
  rw [dim_phys,show finrank K T = 3 by
    unfold T L
    rw [finrank_matricesInto,finrank_span_singleton bn,Fintype.card_fin]] at bound
  have d := w.dlow
  have e := w.de
  omega

omit [IsAlgClosed K] in
theorem first_dimension (t : a.PhysicalAtom) : finrank K (firstAt a t).ker = 2 := by
  obtain ⟨u,hu⟩ := first_onto a t
  have ne : firstAt a t ≠ 0 := fun h =>
    one_ne_zero (hu.symm.trans (DFunLike.congr_fun h u))
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  rw [show finrank K (P K) = 3 by simp [P]] at d
  omega

theorem free_four (w : Window a η) (hz : finrank K (Z a η) = 4)
    (b : S K) (kill : ∀ z u, a.secondConductorIntoFamily η z u b = 0) : b = 0 := by
  by_contra bn
  obtain ⟨t,ht⟩ := last_outside a η w hz b bn
  let L := Submodule.span K {b} ⊔ Submodule.span K {t.last}
  have dl : 2 ≤ finrank K L := by
    unfold L
    rw [Submodule.finrank_sup_span_singleton ht,finrank_span_singleton bn]
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  apply no_common_plane (a.secondConductorIntoFamily η) nz hz (dimF η w.nonzero)
    L dl (firstAt a t).ker (first_dimension a t).ge
  intro z u hu
  apply sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (kill z u))
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  rw [LinearMap.mem_ker,atom_rule a η w t z u,LinearMap.mem_ker.mp hu,zero_smul]

theorem different_last (w : Window a η) (hz : finrank K (Z a η) = 4)
    (t s : a.PhysicalAtom) (ne : t.support ≠ s.support) :
    t.last ∉ Submodule.span K {s.last} := by
  intro hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨v,hv⟩ := first_onto a s
  let k := firstAt a t v
  have ex : ∃ u, firstAt a t u ≠ k * firstAt a s u := by
    by_contra! eq
    apply distinct_first a η w t s ne
    apply Submodule.mem_span_singleton.mpr
    refine ⟨k,?_⟩
    funext j
    have h := eq (Pi.single j 1)
    change Pi.single j (1 : K) ⬝ᵥ t.first = k * (Pi.single j (1 : K) ⬝ᵥ s.first) at h
    simpa using h.symm
  obtain ⟨u,hu⟩ := ex
  apply t.last_ne_zero
  apply free_four a η w hz
  intro z x
  have eq (y : P K) : firstAt a t y • atomWord a η t z =
      firstAt a s y • (c • atomWord a η s z) := by
    rw [← atom_rule a η w t z y,← hc,map_smul,atom_rule a η w s z y,smul_comm]
  have ev := eq v
  rw [hv,one_smul] at ev
  have e := eq u
  rw [← ev,smul_smul,mul_comm] at e
  have h : atomWord a η t z = 0 := by
    apply Subtype.ext
    funext j
    by_contra h0
    exact hu (mul_right_cancel₀ (show (atomWord a η t z).val j ≠ 0 from h0)
      (congrFun (congrArg Subtype.val e) j))
  rw [atom_rule a η w t z x,h,smul_zero]

end
end Rank334

#print axioms Rank334.free_four
#print axioms Rank334.different_last
