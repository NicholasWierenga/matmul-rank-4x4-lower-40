module

public import Pure334
public import Boundary334

@[expose] public section

/-! The full supported test space is annihilated on the right by
each compatible column evaluated at the missing first direction.
Its row span therefore determines the corresponding evaluation plane. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (a : Alg K I) (η : P K) (w : Window a η) (hz : finrank K (Z a η) = 3)
include w hz

theorem off_right (u : P K) (G : Set I) (miss : ∀ i ∈ G, word a η u i = 0)
    (D : Col K) (hD : D ∈ compatible a η)
    (C) (hc : C ∈ a.toCoefficients.supportedTests G) : C *ᵥ D u = 0 := by
  obtain ⟨g,gn,_,z,he⟩ := pure a η w hz D hD
  have zero : C * second a η z u = 0 := by
    rw [a.rotate.exact_formula]
    apply Finset.sum_eq_zero
    intro i _
    change (a.toCoefficients.beta (second a η z u) i * a.toCoefficients.gamma C i) • a.U i = 0
    by_cases hi : i ∈ G
    · rw [second_beta,Pi.mul_apply,show a.toCoefficients.alpha (vecMulVec η u) i = 0 from
        miss i hi,zero_mul,zero_mul,zero_smul]
    rw [(Coefficients.mem_supportedTests _ _ _).mp hc i hi,mul_zero,zero_smul]
  rw [he,mul_vecMulVec] at zero
  exact (outerProduct_eq_zero_iff _ _).mp zero |>.resolve_right gn

theorem two_rows (u : P K) (G : Set I) (g : Growing a η u G)
    (L : Submodule K (S K)) (rows : ∀ C ∈ sectionMaps a η G, C.range ≤ L) :
    2 ≤ finrank K L := by
  let Y := sectionMaps a η G
  have dy : finrank K Y = 2 := g.dim
  let B := a.secondConductorIntoFamily η
  have sym : Y ≤ jointSymmetrizer B := (section_sub a η G).trans (H_sym a η w.nonzero)
  by_contra! small
  have he : 5 ≤ finrank K (E a η) := by have := w.low; have := w.de; omega
  have nz : L ≠ ⊥ := by
    intro e
    have d := range_in_line_dim rows
    rw [g.dim,e,finrank_bot,mul_zero] at d
    omega
  obtain ⟨b,hb,bn⟩ := L.ne_bot_iff.mp nz
  obtain ⟨z,v,non⟩ : ∃ z v, B z v b ≠ 0 := by
    by_contra! h
    exact bn (no_common a η w he hz.ge b h)
  have inter : L ⊓ (B z v).ker = ⊥ := by
    have ne : L ⊓ (B z v).ker ≠ L := by
      intro h
      exact non (show b ∈ (B z v).ker from
        (show L ≤ (B z v).ker from h ▸ inf_le_right) hb)
    have d := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left ne)
    exact Submodule.finrank_eq_zero.mp (by omega)
  let _ : AddCommGroup Y := Submodule.addCommGroup (R := K) (M := P K →ₗ[K] S K) _
  let q : Y →ₗ[K] S K := (LinearMap.applyₗ v).comp Y.subtype
  have qi : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C e
    have ev : C.val v = 0 := e
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h : C.val x ∈ L ⊓ (B z v).ker := by
      refine ⟨rows _ C.property ⟨x,rfl⟩,?_⟩
      change B z v (C.val x) = 0
      rw [sym C.property z v x,ev,map_zero]
    rw [inter] at h
    exact h
  have sub : q.range ≤ L := by
    rintro _ ⟨C,rfl⟩
    exact rows _ C.property ⟨v,rfl⟩
  have d := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj qi,dy] at d
  exact Nat.not_le_of_lt small d

theorem test_rows (u : P K) (G : Set I) (g : Growing a η u G) :
    2 ≤ finrank K (a.toCoefficients.supportedTestImage G) := by
  apply two_rows a η w hz u G g
  rintro _ ⟨C,hC,rfl⟩
  have hc : C ∈ a.toCoefficients.supportedTests G :=
    (Coefficients.mem_supportedTests _ _ _).mpr (mem_coordinateSection.mp hC).2
  change (rowLinearEquiv C).range ≤ _
  rw [rowLinearEquiv_apply]
  exact le_iSup (fun x : a.toCoefficients.supportedTests G => x.val.vecMulLinear.range) ⟨C,hc⟩

theorem eval_orth (u : P K) (G : Set I) (miss : ∀ i ∈ G, word a η u i = 0)
    (D : Col K) (hD : D ∈ compatible a η) :
    D u ∈ coordinateOrthogonal (a.toCoefficients.supportedTestImage G) := by
  change a.toCoefficients.supportedTestImage G ≤ ((dotProductBilin K K).flip (D u)).ker
  apply iSup_le
  intro C
  rintro _ ⟨v,rfl⟩
  change (v ᵥ* C.val) ⬝ᵥ D u = 0
  rw [← dotProduct_mulVec,off_right a η w hz u G miss D hD C.val C.property,dotProduct_zero]

end
end Rank334

#print axioms Rank334.test_rows
#print axioms Rank334.eval_orth
