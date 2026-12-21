module

public import Deletion344

@[expose] public section

/-! Restricting a low-dimensional reading to a generic column
hyperplane preserves its entire image. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {X : Type*} [AddCommGroup X] [Module K X]
    (f : Left (K:=K) →ₗ[K] X) (η : V K)

abbrev rowHyper (η : V K) := matricesInto (S := Fin 3) (coordinateHyperplane η)

def rowOn (i : Fin 3) : V K →ₗ[K] X :=
  f.comp (vecMulVecBilin K K (Pi.single i 1))

def genericReading :=
  ∀ i, η ∈ coordinateOrthogonal (rowOn f i).ker →
    ∀ y, y ∈ coordinateOrthogonal (rowOn f i).ker

theorem generic_lift (good : genericReading f η) (d : finrank K f.range ≤ 2)
    (i : Fin 3) (u : V K) :
    ∃ B ∈ rowHyper η, f B = rowOn f i u := by
  let g := rowOn f i
  have sub : g.range ≤ f.range := by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩
  have cap := (Submodule.finrank_mono sub).trans d
  have dim := g.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  obtain ⟨x,hx,xn⟩ := g.ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K g.ker by omega))
  have ex : ∃ w ∈ g.ker, w ⬝ᵥ η ≠ 0 := by
    by_contra! no
    obtain ⟨y,hy⟩ := exists_dotProduct_eq_one x xn
    have hz : x ⬝ᵥ y = 0 := good i no y x hx
    exact zero_ne_one (hz.symm.trans ((dotProduct_comm _ _).trans hy))
  obtain ⟨w,hw,wn⟩ := ex
  let t := (u ⬝ᵥ η) / (w ⬝ᵥ η)
  let v := u - t • w
  have zero : v ⬝ᵥ η = 0 := by
    unfold v t
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ wn,sub_self]
  refine ⟨vecMulVec (Pi.single i 1) v,?_,?_⟩
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* vecMulVec _ v) = 0
    rw [vecMul_vecMulVec,dotProduct_smul,dotProduct_comm η v,zero,smul_zero]
  change g v = g u
  rw [show v = u - t • w from rfl,map_sub,map_smul,LinearMap.mem_ker.mp hw,smul_zero,sub_zero]

theorem rank_preserved (good : genericReading f η) (d : finrank K f.range ≤ 2) :
    (f.domRestrict (rowHyper η)).range = f.range := by
  rw [LinearMap.range_domRestrict]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨B,_,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨B,rfl⟩
  rw [row_sum B,map_sum]
  apply Submodule.sum_mem
  intro i _
  exact generic_lift f η good d i (B i)

open scoped Classical
variable (a : Rect K I)

abbrev deletedBeta (G : Set I) :=
  projectBeta a G (includeRow (a.toCoefficients.supportedTestImage G))

def GenericDeletion (a : Rect K I) (η : V K) :=
  ∀ G, genericReading (deletedBeta a G) η

theorem generic_open : ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧
    ∀ y, MvPolynomial.eval y g ≠ 0 → GenericDeletion a y := by
  let F := fun ji : Set I × Fin 3 => coordinateOrthogonal (rowOn (deletedBeta a ji.1) ji.2).ker
  obtain ⟨g,hg,openG⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) F
  refine ⟨g,hg,?_⟩
  intro y hy G i h x
  have z := openG y hy (G,i) () (by rw [one_mulVec];exact h) x
  rw [one_mulVec] at z
  exact z

theorem generic_rescale (u : I → Kˣ) (good : GenericDeletion a η) :
    GenericDeletion (a.rescale u) η := by
  intro G
  have eq : (a.rescale u).toCoefficients.supportedTests G =
      a.toCoefficients.supportedTests G := by
    ext B
    rw [Coefficients.mem_supportedTests,Coefficients.mem_supportedTests]
    simp [ExactAlgorithm.rescale,Coefficients.gamma_rescale,Units.ne_zero]
  have same : (a.rescale u).toCoefficients.supportedTestImage G =
      a.toCoefficients.supportedTestImage G := by
    unfold Coefficients.supportedTestImage
    rw [eq]
  rw [deletedBeta,same]
  exact good G

end
end Rect33

#print axioms Rect33.rank_preserved
#print axioms Rect33.generic_open
#print axioms Rect33.generic_rescale

