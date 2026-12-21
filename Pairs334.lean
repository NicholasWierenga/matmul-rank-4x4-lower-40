module

public import Coordinates334

@[expose] public section

/-! At z = 4, any two of the four atom word maps jointly give
coordinates on the whole second conductor. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)

theorem four_split (i j : Fin 4) (ij : i ≠ j) :
    ∃ r s : Fin 4, r ≠ s ∧ ∀ k, k = i ∨ k = j ∨ k = r ∨ k = s := by
  revert ij j i
  decide

variable [IsAlgClosed K] (η : P K) (w : Window a η) (hz : finrank K (Z a η) = 4)
  (ht : Function.Injective (fun j => (t j).support))
include w hz ht

theorem pair_clear (i j : Fin 4) (ij : i ≠ j) (z : Z a η)
    (hi : atomWord a η (t i) z = 0) (hj : atomWord a η (t j) z = 0) : z = 0 := by
  obtain ⟨r,s,_,all⟩ := four_split i j ij
  obtain ⟨u,un,ur,us⟩ := joint_zero a (t r) (t s)
  obtain ⟨f⟩ := last_frame a t η w hz ht
  have zero (k : Fin 4) : a.secondConductorIntoFamily η z u (t k).last = 0 := by
    rw [atom_rule a η w]
    rcases all k with rfl | rfl | rfl | rfl
    · rw [hi,smul_zero]
    · rw [hj,smul_zero]
    · rw [ur,zero_smul]
    rw [us,zero_smul]
  apply (a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz z u _).resolve_right un
  apply LinearMap.ext
  intro x
  rw [← f.expansion x,map_sum]
  simp only [map_smul,zero,smul_zero,Finset.sum_const_zero,LinearMap.zero_apply]

theorem pair_coords (i j : Fin 4) (ij : i ≠ j) :
    Function.Bijective ((atomWord a η (t i)).prod (atomWord a η (t j))) := by
  let T := (atomWord a η (t i)).prod (atomWord a η (t j))
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z eq
    exact pair_clear a t η w hz ht i j ij z (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hz,Module.finrank_prod,dimF η w.nonzero])).mp inj⟩

theorem pair_lift (i j : Fin 4) (ij : i ≠ j) :
    ∃ L : coordinateHyperplane η →ₗ[K] Z a η,
    (∀ x, atomWord a η (t i) (L x) = x) ∧
    (∀ x, atomWord a η (t j) (L x) = 0) ∧
    ∀ k, k ≠ j → Function.Bijective ((atomWord a η (t k)).comp L) := by
  let T := (atomWord a η (t i)).prod (atomWord a η (t j))
  let E := LinearEquiv.ofBijective T (pair_coords a t η w hz ht i j ij)
  let L := E.symm.toLinearMap.comp (LinearMap.inl K _ _)
  have eq (x) : T (L x) = (x,0) := E.apply_symm_apply _
  have h1 (x) : atomWord a η (t i) (L x) = x := congrArg Prod.fst (eq x)
  have h2 (x) : atomWord a η (t j) (L x) = 0 := congrArg Prod.snd (eq x)
  refine ⟨L,h1,h2,?_⟩
  intro k hk
  suffices hi : Function.Injective ((atomWord a η (t k)).comp L) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x e
  rw [← h1 x,pair_clear a t η w hz ht k j hk (L x) e (h2 x),map_zero]

end
end Rank334

#print axioms Rank334.pair_lift
