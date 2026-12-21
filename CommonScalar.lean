module

public import Proportional
public import EightTests

@[expose] public section

/-! All the contracted coefficient maps lie in one fixed line. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

variable (W : Submodule K (V K)) (dw : finrank K W = 3)
  (layer : ∀ v ∈ W, v ≠ 0 → (T.Q v).range = T.d.range)

include dw layer
theorem common_scalar [IsAlgClosed K] :
    ∃ R : coordinateHyperplane η →ₗ[K] P3 K, finrank K R.range ≤ 2 ∧
      ∀ i v, v ∈ W → words a η v i = 0 →
        ∃ c : K, ∀ g, T.Q v (middle a η i g) = c • R g := by
  obtain ⟨G,large,good⟩ := T.eight W dw layer
  have codim : finrank K (InputSpace η) ≤ finrank K G + 1 := by
    rw [T.nine]
    omega
  have van (i v) (hv : v ∈ W) (h : words a η v i = 0) : G ≤ (T.scalarTest i v).ker :=
    fun _ hb => good _ hv _ h _ hb
  by_cases ex : ∃ j w, w ∈ W ∧ words a η w j = 0 ∧ T.scalarTest j w ≠ 0
  · obtain ⟨j,w,hw,hj,nz⟩ := ex
    have wn : w ≠ 0 := by
      intro e
      apply nz
      apply LinearMap.ext
      intro B
      change a.toCoefficients.beta (T.matrixAt w B) j = 0
      rw [e,map_zero,LinearMap.zero_apply,map_zero,Pi.zero_apply]
    let R := (T.Q w).comp (middle a η j)
    have sub : R.range ≤ T.d.range := by
      rintro _ ⟨g,rfl⟩
      exact (layer w hw wn).le ⟨_,rfl⟩
    refine ⟨R,(Submodule.finrank_mono sub).trans_eq T.plane_dimension,?_⟩
    intro i v hv hi
    obtain ⟨c,e⟩ := tests_proportional (K:=K) (X:=InputSpace η)
      G codim _ _ nz (van i v hv hi) (van j w hw hj)
    exact ⟨c,T.proportional _ _ _ _ _ e⟩
  push Not at ex
  refine ⟨0,by rw [LinearMap.range_zero,finrank_bot];decide,?_⟩
  intro i v hv hi
  have eq := T.proportional i i v v 0 (by rw [ex i v hv hi,zero_smul])
  exact ⟨0,fun g => by rw [eq,zero_smul,zero_smul]⟩

end TripleRead
end
end Five39

#print axioms Five39.TripleRead.common_scalar
