module

public import Large334

@[expose] public section

/-! With five atoms the compatible maps are all injective except at
zero. Together with the six-dimensional case this covers all z = 3
possibilities. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem atom_eval (w : Window a η) (t : a.PhysicalAtom)
    (D : Col K) (hD : D ∈ compatible a η) (u v : P K) :
    firstAt a t u * (t.last ⬝ᵥ D v) = firstAt a t v * (t.last ⬝ᵥ D u) := by
  have h := hD t.test (point_mem a η w.one _ (t.isPointWord η w.nonzero w.one)) u v
  rw [ExactAlgorithm.PhysicalAtom.test,vecMul_vecMulVec,vecMul_vecMulVec,
    dotProduct_smul,dotProduct_smul,dotProduct_comm (D v),dotProduct_comm (D u)] at h
  exact h

theorem orth_zero {J : Type*} (L : J → S K) (y : J → S K) [Fintype J]
    (exp : ∀ x, (∑ j, ((x : S K) ⬝ᵥ y j) • L j) = x) (v : S K)
    (kill : ∀ j, L j ⬝ᵥ v = 0) : v = 0 := by
  have zero (x : S K) : x ⬝ᵥ v = 0 := by
    rw [← exp x,sum_dotProduct]
    simp [smul_dotProduct,kill]
  funext r
  simpa using zero (Pi.single r 1)

variable [IsAlgClosed K] (w : Window a η) (hz : finrank K (Z a η) = 3)
include w hz

theorem five_inj (t : Fin 5 → a.PhysicalAtom) (ht : Function.Injective (fun j => (t j).support))
    (D : Col K) (hD : D ∈ compatible a η) (hn : D ≠ 0) :
    Function.Injective D := by
  have ne (i j : Fin 5) (h : i ≠ j) : (t i).support ≠ (t j).support := fun e => h (ht e)
  have off (i : Fin 5) (v : P K) (h : ∀ j, j ≠ i → (t j).last ⬝ᵥ D v = 0) : D v = 0 := by
    let s := fun j : Fin 4 => t (i.succAbove j)
    obtain ⟨f⟩ := Three.last_frame a η s w hz (ht.comp (show Function.Injective i.succAbove from Fin.succAbove_right_injective))
    exact orth_zero _ f.y f.expansion (D v) (fun j => h _ (Fin.succAbove_ne _ _))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  by_contra un
  apply hn
  apply LinearMap.ext
  intro v
  apply off 0 v
  intro i _
  by_contra bad
  have ui : firstAt a (t i) u = 0 := by
    have h := atom_eval a η w (t i) D hD u v
    rw [hu,dotProduct_zero,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right bad
  obtain ⟨j,ji,uj⟩ : ∃ j, j ≠ i ∧ firstAt a (t j) u = 0 := by
    by_contra! none
    apply bad
    rw [off i v (by
      intro j ji
      have h := atom_eval a η w (t j) D hD u v
      rw [hu,dotProduct_zero,mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (none j ji)),dotProduct_zero]
  obtain ⟨x,xi,xj⟩ := separate_first a η w (t i) (t j) (ne i j ji.symm)
  have dx : D x = 0 := by
    apply off i x
    intro k ki
    by_cases kj : k = j
    · subst k
      obtain ⟨y,hy⟩ := first_onto a (t j)
      have h := atom_eval a η w (t j) D hD y x
      rwa [hy,xj,one_mul,zero_mul] at h
    have uk := Three.first_triple a η w hz _ _ _ (ne i j ji.symm) (ne i k ki.symm)
      (ne j k (Ne.symm kj)) u un ui uj
    have h := atom_eval a η w (t k) D hD u x
    rw [hu,dotProduct_zero,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left uk
  have h := atom_eval a η w (t i) D hD x v
  rw [dx,dotProduct_zero,mul_zero] at h
  exact mul_ne_zero xi bad h

theorem three_inj (D : Col K) (hD : D ∈ compatible a η) (hn : D ≠ 0) : Function.Injective D := by
  have lo := w.low
  have de := w.de
  have hi := w.ehigh
  by_cases e : finrank K (E a η) = 6
  · exact compatible_injective a η w e D hD hn
  have eq : finrank K (E a η) = finrank K (Rank344.D a η) := by omega
  have f := zero_growth_atoms a η w eq
  rw [show finrank K (E a η) = 5 by omega] at f
  obtain ⟨t,ht,_⟩ := f
  exact five_inj a η w hz t ht D hD hn

theorem three_dim : finrank K (compatible a η) = 2 := by
  have lo := family_cap a η w.toNormal
  have hi : finrank K (compatible a η) ≤ 2 := by
    let _ : AddCommGroup (compatible a η) :=
      Submodule.addCommGroup (R := K) (M := Col K) (compatible a η)
    apply Pencil.bound (K := K) (A := ↥(compatible a η)) (W := S K) (r := 3)
      (show finrank K (S K) = 3+1 by simp [S]) (compatible a η).subtype
    intro D u h
    by_cases hd : D.val = 0
    · exact Or.inl (Subtype.ext hd)
    exact Or.inr ((three_inj a η w hz D.val D.property hd) (h.trans (map_zero D.val).symm))
  omega

end
end Rank334

#print axioms Rank334.three_dim
#print axioms Rank334.three_inj
