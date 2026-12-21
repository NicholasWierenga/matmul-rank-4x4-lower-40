module

public import WitnessThree

@[expose] public section

/-! The triple reading ranks can be preserved simultaneously
on an open set of choices of the column. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def correct (r : V K) : V K →ₗ[K] End K (M4 K) where
  toFun f := (r ⬝ᵥ f) • LinearMap.id -
    ((vecMulVecBilin K K).flip r).comp ((mulVecBilin K K).flip f)
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro B
    change (r ⬝ᵥ (f+g)) • B - vecMulVec (B *ᵥ (f+g)) r =
      ((r ⬝ᵥ f) • B - vecMulVec (B *ᵥ f) r) + ((r ⬝ᵥ g) • B - vecMulVec (B *ᵥ g) r)
    rw [dotProduct_add,add_smul,mulVec_add,add_vecMulVec]
    abel
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro B
    change (r ⬝ᵥ (c • f)) • B - vecMulVec (B *ᵥ (c • f)) r =
      c • ((r ⬝ᵥ f) • B - vecMulVec (B *ᵥ f) r)
    rw [dotProduct_smul,smul_eq_mul,mul_smul,mulVec_smul,smul_vecMulVec,smul_sub]

def corrected (T : M4 K →ₗ[K] X) (r : V K) : V K →ₗ[K] M4 K →ₗ[K] X where
  toFun f := T.comp (correct r f)
  map_add' := by intros;rw [map_add,LinearMap.comp_add]
  map_smul' := by intros;rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

omit [Fintype I] in
theorem retain (T : M4 K →ₗ[K] X) (small : finrank K X ≤ 3) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧
      ∀ f ∈ S, ∀ B, ∃ A : M4 K, A *ᵥ f = 0 ∧ T A = T B := by
  obtain ⟨u,un,surj⟩ := witness T small
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ un
  let H := corrected T r
  have all : T.range ≤ (H u).range := by
    intro z hz
    obtain ⟨B,hb,e⟩ := surj z hz
    refine ⟨B,?_⟩
    change T ((r ⬝ᵥ u) • B - vecMulVec (B *ᵥ u) r) = z
    rw [hb,zero_vecMulVec,sub_zero,hr,one_smul,e]
  obtain ⟨S,op,ne,best⟩ := best_rank H
  refine ⟨S,op,ne,?_⟩
  intro f hf B
  have sub : (H f).range ≤ T.range := by
    rintro _ ⟨A,rfl⟩
    exact ⟨correct r f A,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub
    ((Submodule.finrank_mono all).trans (best f hf u))
  obtain ⟨A,hA⟩ := eq.ge (show T B ∈ T.range from ⟨_,rfl⟩)
  refine ⟨correct r f A,?_,hA⟩
  change ((r ⬝ᵥ f) • A - vecMulVec (A *ᵥ f) r) *ᵥ f = 0
  rw [sub_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,sub_self]

end
end High39.Last
