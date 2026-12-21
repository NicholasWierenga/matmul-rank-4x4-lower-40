module

public import PairRows40

@[expose] public section

/-! Once a coordinate vanishes, its support determines the
second column modulo η. Either a nonzero first input is lost on
the support, or the two-column product fills its full target. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


def faithful (a : Square K I) (y : I → K) :=
  ∀ C : M4 K, a.toCoefficients.alpha C * y = 0 → C = 0

namespace Incidence
variable (Q : Incidence a η θ y) (A : Scene a η)
include Q A

theorem absent_of_faithful (good : faithful a y) (i : I) (dead : y i = 0) :
    i ∈ absent a η θ := by
  let M := (LinearMap.mulRight K y).comp (pairSource a η θ)
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    apply source_inj a A.prep.hη Q.out
    rw [map_zero,source_formula]
    change pairSource a η θ u * y = 0 at h
    rw [source_formula] at h
    rw [good _ h,map_zero]
  have eq : M.range = pairTarget a η θ := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨u,rfl⟩
      exact Q.hit u
    rw [LinearMap.finrank_range_of_inj inj,pairTarget,a.finrank_betaInto,Fintype.card_fin,
      pairRows_dim A.prep.hη Q.out,Module.finrank_prod,show finrank K (V K) = 4 by simp [V]]
  intro w hw
  obtain ⟨x,rfl⟩ := eq.ge hw
  change pairSource a η θ x i * y i = 0
  rw [dead,mul_zero]

theorem absent_column (good : faithful a y) (i : I) (dead : y i = 0) (x : V K) :
    a.V i *ᵥ x ∈ coordinateOrthogonal (pairRows η θ) := by
  intro h hh
  change h ⬝ᵥ (a.rotate.U i *ᵥ x) = 0
  rw [← Coefficients.alpha_hyperplaneInput_apply a.rotate.toCoefficients]
  apply Q.absent_of_faithful A good i dead
  refine ⟨vecMulVec x h,?_,rfl⟩
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨r,rfl⟩
  rw [vecMulLinear_apply,vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ hh

end Incidence

omit [Fintype I] in
theorem vanish_transfer {w f : I → K} (e : {i | y i = 0} = {i | w i = 0}) (h : f*y = 0) :
    f*w = 0 := by
  funext i
  rw [Pi.mul_apply,Pi.zero_apply]
  rcases mul_eq_zero.mp (congrFun h i) with h|h
  · rw [show f i = 0 from h,zero_mul]
  exact mul_eq_zero.mpr (Or.inr (show i ∈ {i | w i = 0} by rw [← e];exact h))

omit [Fintype I] in
theorem orth_size (hn : η ≠ 0) (out : θ ∉ Submodule.span K {η}) :
    finrank K (coordinateOrthogonal (pairRows η θ)) = 2 := by
  rw [finrank_coordinateOrthogonal,pairRows_dim hn out,Fintype.card_fin]

omit [Fintype I] in
theorem first_orth (η θ : V K) : η ∈ coordinateOrthogonal (pairRows η θ) :=
  fun h hh => (dotProduct_comm h η).trans (show η ⬝ᵥ h = 0 from hh.1)

omit [Fintype I] in
theorem second_orth (η θ : V K) : θ ∈ coordinateOrthogonal (pairRows η θ) :=
  fun h hh => (dotProduct_comm h θ).trans (show θ ⬝ᵥ h = 0 from hh.2)

theorem Scene.same_missing [Infinite K] (A : Scene a η)
    (small : finrank K (dualTest a η).ker ≤ 15)
    {w : I → K} {φ : V K} (P : Incidence a η θ y) (Q : Incidence a η φ w)
    (i : I) (dead : y i = 0) (e : {i | y i = 0} = {i | w i = 0}) :
    φ ∈ coordinateOrthogonal (pairRows η θ) := by
  let U := coordinateOrthogonal (pairRows η θ)
  let W := coordinateOrthogonal (pairRows η φ)
  let L := Submodule.span K {η}
  have inU : L ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr (first_orth _ _)
  have inW : L ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr (first_orth _ _)
  have strict : L < U ⊓ W := by
    apply lt_of_le_not_ge (le_inf inU inW)
    intro sub
    by_cases good : faithful a y
    · have gw : faithful a w := fun C h => good _ (vanish_transfer e.symm h)
      have wi : w i = 0 := (show i ∈ {i | w i = 0} by rw [← e];exact dead)
      have inc : (a.V i).mulVecLin.range ≤ L := by
        rintro _ ⟨x,rfl⟩
        exact sub ⟨P.absent_column A good i dead x,Q.absent_column A gw i wi x⟩
      have ne : (a.V i).mulVecLin.range ≠ ⊥ := by
        intro bot
        apply (A.prep.hn i).2.1
        ext r s
        have h : a.V i *ᵥ Pi.single s 1 = 0 := bot.le ⟨_,rfl⟩
        simpa using congrFun h r
      have eq := Submodule.eq_of_le_of_finrank_le inc
        ((finrank_span_singleton A.prep.hη).le.trans (Submodule.one_le_finrank_iff.mpr ne))
      have im : η ∈ (a.V i).mulVecLin.range := eq.ge (Submodule.subset_span (Set.mem_singleton _))
      have d := LinearMap.finrank_range_of_inj (A.prep.hreg i im)
      rw [eq,show finrank K L = 1 from finrank_span_singleton A.prep.hη,
        show finrank K (V K) = 4 by simp [V]] at d
      contradiction
    unfold faithful at good
    push Not at good
    obtain ⟨C,hC,cn⟩ := good
    have fixed : C ∈ fixedColumnSpace (Q:=Fin 4) η := by
      apply (transpose_mem_matricesInto_span_iff η C).mp
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨x,rfl⟩
      rw [vecMulLinear_apply,vecMul_transpose]
      exact sub ⟨P.dead_columns A small C hC x,
        Q.dead_columns A small C (vanish_transfer e hC) x⟩
    obtain ⟨u,rfl⟩ := fixed
    have m : words a η u = 0 :=
      (A.prep.hnz _ (words_mem _ _ u) _ P.base hC).resolve_right P.active
    exact cn (a.alpha_injective (m.trans (map_zero _).symm))
  have big := Submodule.finrank_lt_finrank_of_lt strict
  rw [show finrank K L = 1 from finrank_span_singleton A.prep.hη] at big
  have eq := Submodule.eq_of_le_of_finrank_le
    (show U ⊓ W ≤ W from inf_le_right) ((orth_size A.prep.hη Q.out).le.trans big)
  exact (eq.ge (second_orth η φ)).1


end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Scene.same_missing
