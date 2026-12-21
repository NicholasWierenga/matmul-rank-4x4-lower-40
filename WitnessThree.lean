module

public import OneClass

@[expose] public section

/-! Every triple of scalar matrix readings has full image on
matrices killing some nonzero vector. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

omit [Fintype I] [FiniteDimensional K X] in
theorem readings_span (T : M4 K →ₗ[K] X) :
    T.range = Submodule.span K {x | ∃ y z, T (vecMulVec y z) = x} := by
  apply le_antisymm
  · rintro _ ⟨A,rfl⟩
    have e : (∑ i, vecMulVec (Pi.single i 1) (A i)) = A := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
    rw [← e,map_sum]
    exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨_,_,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨y,z,rfl⟩
  exact ⟨_,rfl⟩

omit [Fintype I] in
theorem witness (T : M4 K →ₗ[K] X) (small : finrank K X ≤ 3) :
    ∃ y : V K, y ≠ 0 ∧ ∀ z ∈ T.range, ∃ B : M4 K, B *ᵥ y = 0 ∧ T B = z := by
  let S := {x | ∃ y z, T (vecMulVec y z) = x}
  obtain ⟨p,hp,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  change ∀ i, ∃ y z, T (vecMulVec y z) = p i at hp
  choose a b e using hp
  let D : V K →ₗ[K] Fin (finrank K (Submodule.span K S)) → K :=
    LinearMap.pi fun i => dotProductBilin K K (b i)
  have ne : D.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
      show finrank K (V K) = 4 by simp [V]]
    exact ((Submodule.span K S).finrank_le.trans small).trans_lt (by decide))
  obtain ⟨y,hy,yn⟩ := D.ker.ne_bot_iff.mp ne
  refine ⟨y,yn,?_⟩
  let H : Submodule K (M4 K) := ((mulVecBilin K K).flip y).ker
  have sub : T.range ≤ H.map T := by
    rw [show T.range = Submodule.span K S from readings_span T,← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨_,?_,e i⟩
    change vecMulVec (a i) (b i) *ᵥ y = 0
    rw [vecMulVec_mulVec,show b i ⬝ᵥ y = 0 from congrFun (LinearMap.mem_ker.mp hy) i,
      op_smul_eq_smul,zero_smul]
  exact fun _ h => sub h

end
end High39.Last
