module

public import Budget344
public import MMRank.TensorRank

@[expose] public section

/-! For a simple test C on a label set G, the span of U on
the active support and the span of V on all of G have dimensions
summing to at most |G| plus the middle dimension. -/
namespace Rect33
open MMRank Matrix Module
open scoped Classical
noncomputable section
variable {K I P Q S : Type*} [Field K] [Fintype I] [Fintype P] [Fintype Q] [Fintype S]

theorem composition_bound {X Y Z : Type*}
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup Z] [Module K Z]
    (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) :
    finrank K g.range + finrank K f.range ≤ finrank K Y + finrank K (g.comp f).range := by
  have h := finrank_range_add_le_of_injective g f.range.subtype f.range.subtype_injective
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  rwa [LinearMap.range_comp]

variable (a : ExactAlgorithm K P Q S I) (G : Set I)

def restrictedBeta : Matrix S Q K →ₗ[K] (G → K) :=
  LinearMap.pi (fun i : G => (LinearMap.proj i.val).comp a.toCoefficients.beta)

theorem restricted_beta_dim : finrank K (restrictedBeta a G).range =
    finrank K (Submodule.span K (a.V '' G)) := by
  let g := LinearMap.pi (fun i : G => (Module.Dual.eval K (Matrix Q S K)) (a.V i))
  have eq : g.range ≤ (restrictedBeta a G).range := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨B,hB,_⟩ := exists_unique_trace_representation f
    exact ⟨B,funext fun i => (hB (a.V i)).symm⟩
  have rev : (restrictedBeta a G).range ≤ g.range := by
    rintro _ ⟨B,rfl⟩
    exact ⟨(traceLinearMap Q K K).comp (mulRightLinearMap Q K B),rfl⟩
  rw [le_antisymm rev eq]
  unfold g
  rw [finrank_range_familyEvaluation]
  rw [Set.image_eq_range]

def weightedU (C : Matrix P S K) : (G → K) →ₗ[K] Matrix P Q K :=
  Fintype.linearCombination K (fun i : G => a.toCoefficients.gamma C i.val • a.U i.val)

def support (C : Matrix P S K) : Set I := {i | a.toCoefficients.gamma C i ≠ 0}

theorem support_le (C : Matrix P S K) (hc : C ∈ a.toCoefficients.supportedTests G) :
    support a C ⊆ G := by
  intro i hi
  exact Classical.byContradiction (fun hn => hi ((Coefficients.mem_supportedTests _ _ _).mp hc i hn))

theorem active_le (C : Matrix P S K) (hc : C ∈ a.toCoefficients.supportedTests G) :
    Submodule.span K (a.U '' support a C) ≤ (weightedU a G C).range := by
  rw [weightedU,Fintype.range_linearCombination]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  apply (Submodule.smul_mem_iff _ (show a.toCoefficients.gamma C i ≠ 0 from hi)).mp
  exact Submodule.subset_span ⟨⟨i,support_le a G C hc hi⟩,rfl⟩

theorem weighted_prod (C : Matrix P S K) (hc : C ∈ a.toCoefficients.supportedTests G) :
    (weightedU a G C).comp (restrictedBeta a G) = mulLeftLinearMap Q K C := by
  apply LinearMap.ext
  intro B
  rw [LinearMap.comp_apply,mulLeftLinearMap_apply,a.rotate.exact_formula]
  simp only [weightedU,Fintype.linearCombination_apply,smul_smul]
  symm
  apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
  intro i hi
  change (a.toCoefficients.beta B i * a.toCoefficients.gamma C i) • a.U i = 0
  rw [(Coefficients.mem_supportedTests _ _ _).mp hc i hi,mul_zero,zero_smul]

theorem slice_inequality (p : P → K) (b : S → K) (pn : p ≠ 0) (bn : b ≠ 0)
    (hc : vecMulVec p b ∈ a.toCoefficients.supportedTests G) :
    finrank K (Submodule.span K (a.U '' support a (vecMulVec p b))) +
      finrank K (Submodule.span K (a.V '' G)) ≤ G.ncard + Fintype.card Q := by
  have h := composition_bound (restrictedBeta a G) (weightedU a G (vecMulVec p b))
  rw [restricted_beta_dim,weighted_prod a G _ hc,← fixedColumnSpace_eq_range_mul p b bn,
    finrank_fixedColumnSpace pn,Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at h
  exact (Nat.add_le_add_right (Submodule.finrank_mono (active_le a G _ hc)) _).trans h

end
end Rect33

#print axioms Rect33.slice_inequality
