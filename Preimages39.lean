module

public import ReductionMap39
public import Avoided39

@[expose] public section

/-! After removal of the point, all words that can occur in a
singular pure table lie in finitely many spaces of dimension at
most two. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {M N : Submodule K (I → K)} (P : Reduction M N)

namespace Reduction

omit [FiniteDimensional K X] in
theorem lost (U : X →ₗ[K] (I → K)) (inj : Function.Injective U) :
    finrank K (P.π.comp U).ker ≤ 1 := by
  have sub : (P.π.comp U).ker.map U ≤ P.π.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  rw [(Submodule.equivMapOfInjective _ inj (P.π.comp U).ker).finrank_eq]
  exact (Submodule.finrank_mono sub).trans P.small

include P in
theorem preimages (U : X →ₗ[K] (I → K)) (inj : Function.Injective U)
    (sub : U.range ≤ conductor N M) (q : I → K) :
    ∃ W : Set (I → K), W.Finite ∧ ∃ E : W → Submodule K X,
      (∀ t, finrank K (E t) ≤ 2) ∧
      ∀ w : X, ∀ m ∈ M, m ≠ 0 → ∀ c : K, m * U w = c • q → ∃ t, w ∈ E t := by
  obtain ⟨W,fin,all⟩ := finite_lines M _ P.good (P.π q)
  let F := P.π.comp U
  let E (t : W) := (Submodule.span K {t.val}).comap F
  refine ⟨W,fin,E,?_,?_⟩
  · intro t
    have low := (Submodule.finrank_mono (show E t ⊓ F.ker ≤ F.ker from inf_le_right)).trans (P.lost U inj)
    have le : (E t).map F ≤ Submodule.span K {t.val} := Submodule.map_comap_le _ _
    have dim : finrank K (Submodule.span K {t.val}) ≤ 1 := by
      by_cases h : t.val = 0
      · rw [h,Submodule.span_zero_singleton,finrank_bot];decide
      exact (finrank_span_singleton h).le
    have hi := (Submodule.finrank_mono le).trans dim
    have e := count_kernel F (E t)
    omega
  intro w m hm mn c e
  have eq : m * P.π (U w) = c • P.π q := by rw [← P.comm _ hm,e,map_smul]
  obtain ⟨t,ht,h⟩ := all _ hm mn _ ⟨_,sub ⟨w,rfl⟩,rfl⟩ c eq
  exact ⟨⟨t,ht⟩,h⟩

end Reduction
end
end Length39.Section
#print axioms Length39.Section.Reduction.preimages
