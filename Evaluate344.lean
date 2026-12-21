module

public import Evaluation344

@[expose] public section

/-! Evaluation of the readings together with the four diagonal maps. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K : Type*} [Field K]

theorem on_subspace {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y]
    (f : X →ₗ[K] Y) (U W : Submodule K X) (sub : U ≤ W) :
    finrank K (W.map f) + finrank K U ≤ finrank K W + finrank K (U.map f) := by
  have h := finrank_range_add_le_of_injective (f.domRestrict W)
    (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  rw [show (f.domRestrict W).comp (Submodule.inclusion sub) = f.domRestrict U from rfl,
    LinearMap.range_domRestrict,LinearMap.range_domRestrict] at h
  exact h

theorem quotient_bound {Y : Type*} [AddCommGroup Y] [Module K Y]
    (u : Three K) (un : u ≠ 0) (B : V K →ₗ[K] Y)
    (U : Submodule K (V K →ₗ[K] Three K))
    (rep : ∀ F ∈ U, ∃ (R : Y →ₗ[K] Three K) (s : V K),
      ∀ x, F x = R (B x) + (s ⬝ᵥ x) • u) :
    finrank K U ≤ 2 * finrank K B.range + 4 := by
  let L := Submodule.span K {u}
  let Q := (Three K) ⧸ L
  let pr : (V K →ₗ[K] Three K) →ₗ[K] (V K →ₗ[K] Q) := L.mkQ.compRight K
  have k : finrank K pr.ker ≤ 4 := by
    have h (F) (hF : F ∈ pr.ker) : F.range ≤ L := by
      rintro _ ⟨x,rfl⟩
      have z : L.mkQ (F x) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hF) x
      simpa using z
    have lo := range_in_line_dim h
    rw [show finrank K (V K) = 4 by simp [V],finrank_span_singleton un] at lo
    exact lo
  let T : (B.range →ₗ[K] Q) →ₗ[K] (V K →ₗ[K] Q) :=
    { toFun := fun R => R.comp B.rangeRestrict
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have sub : U.map pr ≤ T.range := by
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨R,s,he⟩ := rep F hF
    refine ⟨(L.mkQ.comp R).domRestrict B.range,?_⟩
    apply LinearMap.ext
    intro x
    change L.mkQ (R (B x)) = L.mkQ (F x)
    have z : L.mkQ u = 0 := by simp [L]
    rw [he,map_add,map_smul,z,smul_zero,add_zero]
  have eq : finrank K Q = 2 := by
    unfold Q L
    rw [Submodule.finrank_quotient,finrank_span_singleton un]
    simp [Three]
  have r := (Submodule.finrank_mono sub).trans T.finrank_range_le
  rw [Module.finrank_linearMap,eq,mul_comm] at r
  have lo := on_subspace pr U ⊤ le_top
  rw [Submodule.map_top,finrank_top] at lo
  have h := pr.finrank_range_add_finrank_ker
  omega

end
end Rect33

#print axioms Rect33.quotient_bound

