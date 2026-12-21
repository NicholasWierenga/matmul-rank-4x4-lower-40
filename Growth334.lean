module

public import Atoms334
public import Split334
public import Eval334

@[expose] public section

/-! The active block with two-dimensional multiplier restriction
has a two-dimensional physical test space. All other blocks supply
disjoint atoms. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem plane_argument (L : Submodule K (P K)) (d : finrank K L = 2) :
    ∃ u : P K, u ≠ 0 ∧ ∀ (n : ℕ) (C : Matrix (Fin 3) (Fin n) K),
      C.transpose ∈ matricesInto (S := Fin n) L → u ᵥ* C = 0 := by
  have h := finrank_coordinateOrthogonal L
  rw [d,Fintype.card_fin] at h
  have hn : coordinateOrthogonal L ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨u,hu,un⟩ := (coordinateOrthogonal L).ne_bot_iff.mp hn
  refine ⟨u,un,?_⟩
  intro n C hc
  funext j
  have hl : Pi.single j 1 ᵥ* C.transpose ∈ L := (mem_matricesInto _ _).mp hc ⟨_,rfl⟩
  rw [vecMul_transpose] at hl
  have hz : C *ᵥ Pi.single j 1 ⬝ᵥ u = 0 := hu _ hl
  rw [dotProduct_comm,dotProduct_mulVec] at hz
  simpa using hz

variable [IsAlgClosed K] (a : Alg K I) (η : P K)

abbrev sectionPhys (G : Set I) :=
  (coordinateSection K (E a η) G).comap a.toCoefficients.gamma

abbrev sectionMaps (G : Set I) :=
  (sectionPhys a η G).map rowLinearEquiv.toLinearMap

omit [IsAlgClosed K] in
theorem section_dim (G : Set I) :
    finrank K (sectionMaps a η G) = finrank K (coordinateSection K (E a η) G) := by
  have sub : coordinateSection K (E a η) G ≤ a.toCoefficients.gamma.range :=
    fun _ h => mul_conductor_le (M a η) _ (mem_coordinateSection.mp h).1
  rw [sectionMaps,LinearEquiv.finrank_map_eq,
    (Submodule.equivMapOfInjective _ a.gamma_injective (sectionPhys a η G)).finrank_eq]
  unfold sectionPhys
  rw [Submodule.map_comap_eq,inf_eq_right.mpr sub]

omit [IsAlgClosed K] in
theorem section_sub (G : Set I) : sectionMaps a η G ≤ H a η := by
  apply Submodule.map_mono
  exact fun _ h => (mem_coordinateSection.mp h).1

structure Growing (u : P K) (G : Set I) : Prop where
  nonzero : u ≠ 0
  card : 6 ≤ G.ncard
  letters : ∀ i ∈ G, word a η u i = 0
  eval : ∀ C ∈ sectionMaps a η G, C u = 0
  dim : finrank K (sectionMaps a η G) = 2
  word_rank : finrank K (coordinateRestriction (M a η) G).range = 2
  image : ∃ d : I → K, G = {i | d i ≠ 0} ∧
    (M a η).map (LinearMap.mulRight K d) = coordinateSection K (E a η) G
  unstable : ¬ M a η * coordinateSection K (E a η) G ≤ coordinateSection K (E a η) G

theorem growing (w : Window a η)
    (growth : finrank K (E a η) = finrank K (D a η) + 1) :
    ∃ u G, Growing a η u G ∧ ∃ X : Submodule K (I → K),
      X ≤ E a η ∧ M a η * X = X ∧ finrank K (E a η) ≤ 2 + finrank K X := by
  obtain ⟨d,hd,X,dim,sub,stable,big,cover⟩ :=
    split_growth (M a η) a.toCoefficients.gamma.range w.one growth
  let G := {i | d i ≠ 0}
  let y : D a η := ⟨d,hd⟩
  obtain ⟨L,dl,cols,_⟩ := a.conductor_support_stationary_columns η w.nonzero w.gen y
  change finrank K L = finrank K ((M a η).map (LinearMap.mulRight K d)) at dl
  rw [dim] at dl
  obtain ⟨u,un,ann⟩ := plane_argument L dl
  have hu (i) (hi : i ∈ G) : word a η u i = 0 := by
    change trace (a.U i * vecMulVec η u) = 0
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec,ann 3 _ (cols _ hi),
      zero_dotProduct]
  have ev : ∀ C ∈ sectionMaps a η G, C u = 0 := by
    rintro _ ⟨C,hC,rfl⟩
    have hc : C ∈ a.toCoefficients.supportedTests G := by
      apply (Coefficients.mem_supportedTests _ _ _).mpr
      exact (mem_coordinateSection.mp hC).2
    change rowLinearEquiv C u = 0
    rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]
    exact ann 4 C (a.supportedTests_columns L G cols ⟨C,hc⟩)
  have bound := evaluation_kernel a η w growth u un _ (section_sub a η G) ev
  have hi : (M a η).map (LinearMap.mulRight K d) ≤ coordinateSection K (E a η) G := by
    rintro _ ⟨m,hm,rfl⟩
    refine mem_coordinateSection.mpr ⟨Submodule.mul_mem_mul hm hd,?_⟩
    intro i h
    change m i * d i = 0
    rw [show d i = 0 from not_ne_iff.mp h,mul_zero]
  have dim2 : finrank K (sectionMaps a η G) = 2 :=
    le_antisymm bound (dim.ge.trans ((Submodule.finrank_mono hi).trans (section_dim a η G).ge))
  have size : 6 ≤ G.ncard := by
    have hh := a.finrank_conductor_support_span η w.nonzero w.gen y
    change finrank K (Submodule.span K (a.U '' G)) =
      Fintype.card (Fin 3) * finrank K ((M a η).map (LinearMap.mulRight K d)) at hh
    rw [dim,Fintype.card_fin] at hh
    exact hh.ge.trans (a.finrank_span_coefficients_le_ncard G)
  have unstable : ¬ M a η * coordinateSection K (E a η) G ≤ coordinateSection K (E a η) G := by
    intro hg
    have sec : coordinateSection K (E a η) G ≤ a.toCoefficients.gamma.range :=
      fun _ h => mul_conductor_le (M a η) _ (mem_coordinateSection.mp h).1
    have hs : X ≤ a.toCoefficients.gamma.range := sub.trans (mul_conductor_le _ _)
    have h0 : E a η ≤ D a η := big.trans (sup_le
      ((mul_le_iff_le_conductor _ _ _).mp (hg.trans sec))
      ((mul_le_iff_le_conductor _ _ _).mp (stable.le.trans hs)))
    have bound0 := Submodule.finrank_mono h0
    omega
  have img := Submodule.eq_of_le_of_finrank_le hi ((section_dim a η G).ge.trans (dim2.le.trans dim.ge))
  rw [finrank_mul_word_eq_restriction] at dim
  refine ⟨u,G,⟨un,size,hu,ev,dim2,dim,⟨d,rfl,img⟩,unstable⟩,X,sub,stable,?_⟩
  rw [section_dim] at dim2
  change finrank K (E a η) ≤ finrank K (coordinateSection K (E a η) G) + finrank K X at cover
  rwa [dim2] at cover

theorem growth_atoms (w : Window a η)
    (growth : finrank K (E a η) = finrank K (D a η) + 1) :
    ∃ t : Fin (finrank K (E a η) - 2) → a.PhysicalAtom,
      Function.Injective (fun j => (t j).support) := by
  obtain ⟨_,_,_,X,hx,st,cover⟩ := growing a η w growth
  obtain ⟨t,ht,_⟩ := invariant_atoms a η w X (hx.trans (mul_conductor_le _ _)) st
    (finrank K (E a η) - 2) (by omega)
  exact ⟨t,ht⟩

end
end Rank334

#print axioms Rank334.growth_atoms
