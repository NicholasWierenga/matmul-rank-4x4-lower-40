module

public import Multiplicity
public import PairGeometry
public import PairBounds

@[expose] public section

/-! A lower bound of fourteen for the product with every plane of
projected multipliers. At equality all three omitted labels are needed. -/
namespace Rank38
open Matrix Module MMRank Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K) (u v : P3 K)

abbrev cu : D2 a η J u v →ₗ[K] M4 K :=
  conductorLift a.toCoefficients.gamma a.gamma_injective (M2 a η J u v)
    ⟨word a η J u,Submodule.subset_span (by simp)⟩

abbrev cv : D2 a η J u v →ₗ[K] M4 K :=
  conductorLift a.toCoefficients.gamma a.gamma_injective (M2 a η J u v)
    ⟨word a η J v,Submodule.subset_span (by simp)⟩

theorem gamma_u (d : D2 a η J u v) :
    a.toCoefficients.gamma (cu a η J u v d) = word a η J u * d.val :=
  map_conductorLift _ a.gamma_injective _ _ _

theorem gamma_v (d : D2 a η J u v) :
    a.toCoefficients.gamma (cv a η J u v d) = word a η J v * d.val :=
  map_conductorLift _ a.gamma_injective _ _ _

theorem pair_reciprocity (hη : η ≠ 0) (d : D2 a η J u v) :
    (u ᵥ* J) ᵥ* cv a η J u v d = (v ᵥ* J) ᵥ* cu a η J u v d := by
  apply hyperplaneInput_injective η hη
  apply Subtype.ext
  rw [hyperplaneInput_val,hyperplaneInput_val,
    ← vecMulVec_mul η (u ᵥ* J),← vecMulVec_mul η (v ᵥ* J)]
  rw [a.rotate.rotate.exact_formula,a.rotate.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.gamma (cv a η J u v d) i * word a η J u i) • a.V i =
    (a.toCoefficients.gamma (cu a η J u v d) i * word a η J v i) • a.V i
  rw [gamma_u,gamma_v,Pi.mul_apply,Pi.mul_apply]
  congr 1
  ring

theorem pair_swap (d : D2 a η J u v) (z : Pairs a η J u v) :
    cu a η J u v d * secondPair a η J u v z = cv a η J u v d * firstPair a η J u v z := by
  rw [a.rotate.exact_formula,a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (secondPair a η J u v z) i *
    a.toCoefficients.gamma (cu a η J u v d) i) • a.U i =
    (a.toCoefficients.beta (firstPair a η J u v z) i *
    a.toCoefficients.gamma (cv a η J u v d) i) • a.U i
  rw [gamma_u,gamma_v,Pi.mul_apply,Pi.mul_apply]
  congr 1
  have h := congrFun (pair_relation a η J u v z) i
  simp only [Pi.mul_apply] at h
  linear_combination -(d.val i) * h

def bothRows : D2 a η J u v →ₗ[K] V K →ₗ[K] rowPairs a η J u v where
  toFun d := ((cu a η J u v d).vecMulLinear.prod
    (cv a η J u v d).vecMulLinear).codRestrict _ (by
      intro x z
      change (x ᵥ* cu a η J u v d) ᵥ* secondPair a η J u v z =
        (x ᵥ* cv a η J u v d) ᵥ* firstPair a η J u v z
      rw [vecMul_vecMul,vecMul_vecMul,pair_swap])
  map_add' d e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (x ᵥ* cu a η J u v (d+e),x ᵥ* cv a η J u v (d+e)) =
      (x ᵥ* cu a η J u v d + x ᵥ* cu a η J u v e,x ᵥ* cv a η J u v d + x ᵥ* cv a η J u v e)
    rw [map_add,map_add,vecMul_add,vecMul_add]
  map_smul' c d := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (x ᵥ* cu a η J u v (c • d),x ᵥ* cv a η J u v (c • d)) =
      (c • (x ᵥ* cu a η J u v d),c • (x ᵥ* cv a η J u v d))
    rw [map_smul,map_smul,vecMul_smul,vecMul_smul]

theorem rows_ker :
    finrank K (bothRows a η J u v).ker ≤ (omitted a η J u v).ncard := by
  classical
  let F := bothRows a η J u v
  let G := omitted a η J u v
  have vanish (d : F.ker) (i : I) (h : i ∉ G) : d.val.val i = 0 := by
    have hu : cu a η J u v d.val = 0 := by
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,map_zero]
      apply LinearMap.ext
      intro x
      exact congrArg Prod.fst (congrArg Subtype.val
        (DFunLike.congr_fun (LinearMap.mem_ker.mp d.property) x))
    have hv : cv a η J u v d.val = 0 := by
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,map_zero]
      apply LinearMap.ext
      intro x
      exact congrArg Prod.snd (congrArg Subtype.val
        (DFunLike.congr_fun (LinearMap.mem_ker.mp d.property) x))
    have h1 := congrFun (gamma_u a η J u v d.val) i
    have h2 := congrFun (gamma_v a η J u v d.val) i
    rw [hu,map_zero,Pi.zero_apply,Pi.mul_apply] at h1
    rw [hv,map_zero,Pi.zero_apply,Pi.mul_apply] at h2
    by_contra hn
    exact h ⟨(mul_eq_zero.mp h1.symm).resolve_right hn,(mul_eq_zero.mp h2.symm).resolve_right hn⟩
  let T : F.ker →ₗ[K] (G → K) := LinearMap.pi fun i =>
    (LinearMap.proj i.val).comp ((D2 a η J u v).subtype.comp F.ker.subtype)
  have hi : Function.Injective T := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hm : i ∈ G
    · exact congrFun h ⟨i,hm⟩
    rw [vanish x i hm,vanish y i hm]
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at hd

theorem image_sub (hη : η ≠ 0) :
    (bothRows a η J u v).range ≤ (skew (rowPairs a η J u v) (u ᵥ* J) (v ᵥ* J)).ker := by
  rintro _ ⟨d,rfl⟩
  exact sub_eq_zero.mpr (pair_reciprocity a η J u v hη d)

theorem if_full [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (reg : NoPairZero (rowPairs a η J u v)) (hd : finrank K (rowPairs a η J u v) = 3)
    (he : (bothRows a η J u v).range =
      (skew (rowPairs a η J u v) (u ᵥ* J) (v ᵥ* J)).ker) :
    omitted a η J u v = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro i ⟨hi,hj⟩
  have h (p : rowPairs a η J u v) :
      (a.W i *ᵥ f) ⬝ᵥ p.val.1 = 0 ∧ (a.W i *ᵥ f) ⬝ᵥ p.val.2 = 0 := by
    let Q := (dotProductBilin K K f).smulRight p
    have hQ (x : P3 K) : Q (x ᵥ* J) = 0 := by
      change (f ⬝ᵥ (x ᵥ* J)) • p = 0
      rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero,zero_smul]
    have mem : Q ∈ (bothRows a η J u v).range := by
      rw [he]
      change (Q (u ᵥ* J)).val.2 - (Q (v ᵥ* J)).val.1 = 0
      rw [hQ,hQ]
      exact sub_self _
    obtain ⟨d,hd'⟩ := mem
    have hu : cu a η J u v d = vecMulVec f p.val.1 := by
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
      apply LinearMap.ext
      intro x
      rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
      exact congrArg Prod.fst (congrArg Subtype.val (DFunLike.congr_fun hd' x))
    have hv : cv a η J u v d = vecMulVec f p.val.2 := by
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
      apply LinearMap.ext
      intro x
      rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
      exact congrArg Prod.snd (congrArg Subtype.val (DFunLike.congr_fun hd' x))
    have h1 := congrFun (gamma_u a η J u v d) i
    have h2 := congrFun (gamma_v a η J u v d) i
    change trace (a.W i * cu a η J u v d) = _ at h1
    change trace (a.W i * cv a η J u v d) = _ at h2
    rw [hu,mul_vecMulVec,trace_vecMulVec,Pi.mul_apply,hi,zero_mul] at h1
    rw [hv,mul_vecMulVec,trace_vecMulVec,Pi.mul_apply,hj,zero_mul] at h2
    exact ⟨by simpa only [dotProduct_comm p.val.1 (a.W i *ᵥ f)] using h1,
      by simpa only [dotProduct_comm p.val.2 (a.W i *ᵥ f)] using h2⟩
  exact rd.hw i (pair_spans _ reg hd _ (fun z => (h z).1) (fun z => (h z).2))

theorem omission_bound [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 37) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14) :
    finrank K (A2 a η J u v) = 14 ∧ (omitted a η J u v).ncard = 3 := by
  obtain ⟨t,h⟩ := slice_exists a η J u v rd.core.h1 ind
  have hz := at_most_six _ _ _ rd.nonzero _ rd.core hr (Ready.robust_at _ _ _ _ _ rd hr)
  obtain ⟨lo,_⟩ := plane_estimate a η J u v t h R rd.core hr hz
  have hk := plane_missing a η J R f rd hr _ (omitted_same a η J u v t h rd.core.h1)
  have reg : NoPairZero (rowPairs a η J u v) := pair_regular a η J u v R rd.core ind ha
  have cap := pair_dim _ reg
  have hnot : v ᵥ* J ∉ Submodule.span K {u ᵥ* J} := by
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    apply ind.out
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c,rows_inj J R rd.core.hR (by rw [map_smul]; exact hc)⟩
  have upper := skew_bound _ reg (u ᵥ* J) (v ᵥ* J) hnot
  have sub := image_sub a η J u v rd.core.hη
  have le := Submodule.finrank_mono sub
  have loss := rows_ker a η J u v
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D2 a η J u v))
    (V₂ := V K →ₗ[K] rowPairs a η J u v) (bothRows a η J u v)
  have strict : finrank K (bothRows a η J u v).range ≤ 8 := by
    by_contra! hlarge
    have hd : finrank K (skew (rowPairs a η J u v) (u ᵥ* J) (v ᵥ* J)).ker ≤
        finrank K (bothRows a η J u v).range := by omega
    have he := Submodule.eq_of_le_of_finrank_le (K := K)
      (V := V K →ₗ[K] rowPairs a η J u v) sub hd
    have empty := if_full a η J u v R f rd reg (by omega) he
    rw [empty,Set.ncard_empty] at loss
    omega
  omega

end
end Rank38
