module

public import PairDimension
public import RetainedWords

@[expose] public section

/-! Mixed products kill both selected columns, by commutativity
and the bilinear identity. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
variable {θ : V K}


theorem second_zero (hn : η ≠ 0) (hr : Fintype.card I = 39)
    (big : finrank K (dualTest a η).range = 27) {z : fullZ a η}
    (hz : z ∈ (contract a η θ).ker) (v : V K) (B : M4 K)
    (be : a.toCoefficients.beta B = words a θ v * z.val) : B *ᵥ θ = 0 := by
  have ne : (coordinateHyperplane v) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [V] : finrank K K < finrank K (V K))
  obtain ⟨p,hp,pn⟩ := (coordinateHyperplane v).ne_bot_iff.mp ne
  obtain ⟨w,wp⟩ := exists_dotProduct_eq_one _ pn
  obtain ⟨C,_,ce⟩ := mixed hn hr big hz w
  have cross : vecMulVec (B *ᵥ θ) w = vecMulVec (C *ᵥ θ) v := by
    rw [← mul_vecMulVec,← mul_vecMulVec,← gammaOut_mul a,← gammaOut_mul a,be,ce]
    exact congrArg (gammaOut a) (mul_left_comm _ _ _)
  have e := congrArg (fun D => D *ᵥ p) cross
  simpa only [vecMulVec_mulVec,wp,show v ⬝ᵥ p = 0 from hp,op_smul_eq_smul,one_smul,zero_smul] using e

theorem both_mem (x : I → K) (sub : x ∈ B0 a η)
    (killed : ∀ B : M4 K, a.toCoefficients.beta B = x → B *ᵥ θ = 0) :
    x ∈ pairTarget a η θ := by
  obtain ⟨B,hB,e⟩ := sub
  refine ⟨B,(mem_matricesInto _ _).mpr ?_,e⟩
  rintro _ ⟨p,rfl⟩
  refine ⟨(mem_matricesInto _ _).mp hB ⟨p,rfl⟩,?_⟩
  change θ ⬝ᵥ (p ᵥ* B) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,killed B e,dotProduct_zero]

theorem retained_product (hn : η ≠ 0) (hr : Fintype.card I = 39)
    (big : finrank K (dualTest a η).range = 27) (θ : V K) :
    (pairSource a η θ).range * retained a η θ ≤ pairTarget a η θ := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨⟨u,v⟩,rfl⟩ _ ⟨z,hz,rfl⟩
  change (words a η u + words a θ v) * z.val ∈ _
  rw [add_mul]
  apply Submodule.add_mem
  · apply both_mem _ (mem_conductor.mp z.property _ (words_mem _ _ _))
    intro B hb
    rw [a.beta_injective (hb.trans (beta_realize a η z u).symm)]
    exact retained_zero hz u
  exact both_mem _ (mixed hn hr big hz v) (second_zero hn hr big hz v)

theorem dual_limit [IsAlgClosed K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (big : finrank K (dualTest a η).range = 27) :
    finrank K (fullZ a η) ≤ finrank K (planeValues a η) + 1 := by
  obtain ⟨θ,ok⟩ := choose_second a prep.hη
  have low := retained_dim a η θ
  have small := ok.one_word prep _ (retained_product prep.hη hr big θ)
  omega

end
end Length39
