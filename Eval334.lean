module

public import Defect334
public import Kill334

@[expose] public section

/-! Evaluation on a nonzero argument has a kernel of dimension at most
two in the two positive-growth cases. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem no_common (w : Window a η) (he : 5 ≤ finrank K (E a η)) (hz : 3 ≤ finrank K (Z a η))
    (b : S K) (kill : ∀ z u, a.secondConductorIntoFamily η z u b = 0) : b = 0 := by
  by_contra bn
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  have hi := common_cap (a.secondConductorIntoFamily η) nz hz (dimF η w.nonzero)
    (Submodule.span K {b}) (finrank_span_singleton bn)
    (fun z u => (Submodule.span_singleton_le_iff_mem _ _).mpr (kill z u))
  have d := (Submodule.finrank_mono (H_sym a η w.nonzero)).trans hi
  rw [dim_H] at d
  omega

theorem no_two (w : Window a η) (he : 5 ≤ finrank K (E a η)) (hz : 3 ≤ finrank K (Z a η))
    (u : P K) (un : u ≠ 0)
    (L : Submodule K (S K)) (dl : finrank K L = 2)
    (hl : L ≤ blocked (a.secondConductorIntoFamily η) u)
    (X : Submodule K (Z a η)) (dx : 2 ≤ finrank K X)
    (kill : ∀ z ∈ X, ∀ v, L ≤ (a.secondConductorIntoFamily η z v).ker) : False := by
  let B := a.secondConductorIntoFamily η
  let G := H a η
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  have sub : G ≤ jointSymmetrizer B := H_sym a η w.nonzero
  have into (C : G) : C.val.range ≤ L :=
    kills_plane B nz (dimF η w.nonzero) X dx L dl kill C.val (sub C.property)
  have zero (C : G) : C.val u = 0 := by
    apply no_common a η w he hz
    intro z v
    rw [sub C.property z v u]
    exact mem_blocked.mp (hl (into C ⟨v,rfl⟩)) z
  let _ : AddCommGroup G := Submodule.addCommGroup (R := K) (M := P K →ₗ[K] S K) _
  have upper := finrank_le_annihilator_capacity (K := K) (V := P K) (W := S K) (Z := ↥G)
    (Submodule.span K {u}) L G.subtype G.subtype_injective into
    (fun C => (Submodule.span_singleton_le_iff_mem _ _).mpr (zero C))
  rw [finrank_span_singleton un,dl,show finrank K (P K) = 3 by simp [P]] at upper
  change finrank K (H a η) ≤ 4 at upper
  rw [dim_H] at upper
  omega

omit [IsAlgClosed K] in
theorem column_orthogonal (z : Z a η) (L : Submodule K (S K))
    (kill : ∀ u, L ≤ (a.secondConductorIntoFamily η z u).ker) (x : P K) :
    (column a η z x).range ≤ coordinateOrthogonal L := by
  rintro _ ⟨u,rfl⟩ y hy
  have b : y ᵥ* second a η z u = 0 := by
    have e := congrArg Subtype.val (LinearMap.mem_ker.mp (kill u hy))
    simp only [ExactAlgorithm.coe_secondConductorIntoFamily,
      ExactAlgorithm.hyperplaneSecondConductorFamily,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.comp_apply,ExactAlgorithm.secondConductorLinearFamily_apply,
      Matrix.vecMulLinear_apply,Submodule.coe_zero] at e
    rw [eval_second]
    exact e
  change y ⬝ᵥ second a η z u *ᵥ x = 0
  rw [dotProduct_mulVec,b,zero_dotProduct]

theorem no_one (w : Window a η) (he : finrank K (E a η) = 6)
    (L : Submodule K (S K)) (dl : finrank K L = 2)
    (z : Z a η) (kill : ∀ v, L ≤ (a.secondConductorIntoFamily η z v).ker) : z = 0 := by
  apply family_inj a η w.toNormal
  rw [map_zero]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change column a η z x = 0
  by_contra dn
  have inj := compatible_injective a η w he _
    (column_compatible a η w.toNormal z x) dn
  have hi := Submodule.finrank_mono (column_orthogonal a η z L kill x)
  rw [LinearMap.finrank_range_of_inj inj,finrank_coordinateOrthogonal,dl,
    Fintype.card_fin,show finrank K (P K) = 3 by simp [P]] at hi
  omega

theorem evaluation_kernel (w : Window a η)
    (growth : finrank K (E a η) = finrank K (D a η) + 1)
    (u : P K) (un : u ≠ 0) (Y : Submodule K (P K →ₗ[K] S K))
    (sub : Y ≤ H a η) (zero : ∀ C ∈ Y, C u = 0) : finrank K Y ≤ 2 := by
  have low := w.low
  have high := w.ehigh
  have d := w.dlow
  have he : 5 ≤ finrank K (E a η) := by omega
  have hz : 3 ≤ finrank K (Z a η) := by omega
  by_contra! big
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  obtain ⟨dl,X,dx,kill⟩ := large_lift (K := K) (A := ↥(Z a η))
    (F := ↥(coordinateHyperplane η)) (a.secondConductorIntoFamily η) nz hz (dimF η w.nonzero) u un
    Y (sub.trans (H_sym a η w.nonzero)) zero big
  by_cases d4 : 4 ≤ finrank K (Z a η)
  · exact no_two a η w he hz u un _ dl le_rfl X (by omega) kill
  have hn : X ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨z,hz',zn⟩ := X.ne_bot_iff.mp hn
  exact zn (no_one a η w (by omega) _ dl z (kill z hz'))

end
end Rank334

#print axioms Rank334.evaluation_kernel
