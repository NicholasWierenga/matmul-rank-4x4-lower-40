module

public import NoDual27

@[expose] public section

/-! At dual rank 26 mixed products have one scalar defect. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


structure Gap (a : Square K I) (η : V K) where
  q : Word K I
  mem : q ∈ (dualTest a η).ker
  σ : Dual K (Word K I)
  one : σ q = 1
  zero : B0 a η ≤ σ.ker
  remove : ∀ w ∈ (dualTest a η).ker, w - σ w • q ∈ B0 a η

theorem base_le (a : Square K I) (η : V K) : B0 a η ≤ (dualTest a η).ker := by
  rintro _ ⟨B,hB,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro x
  rw [from_beta,base_zero hB,dotProduct_zero,zero_smul]
  rfl

theorem gap_of_26 (A : Scene a η) (high : finrank K (dualTest a η).range = 26) :
    Nonempty (Gap a η) ∧ finrank K (dualTest a η).ker ≤ 15 := by
  let B := B0 a η
  let D := (dualTest a η).ker
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
    (V₂:=Double K) (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,A.size,high] at d
  have dd : finrank K D = 13 := Nat.add_left_cancel d
  have db : finrank K B = 12 := b_dim _ _ A.prep.hη
  have out : ¬ D ≤ B := fun le => (by decide : ¬13 ≤ (12:ℕ))
    (dd.ge.trans ((Submodule.finrank_mono le).trans_eq db))
  obtain ⟨q,hq,qn⟩ := Set.not_subset.mp out
  obtain ⟨f,fn,hf⟩ := Submodule.exists_le_ker_of_notMem qn
  let σ := (f q)⁻¹ • f
  have one : σ q = 1 := inv_mul_cancel₀ fn
  have zero : B ≤ σ.ker := by
    intro w hw
    change (f q)⁻¹ • f w = 0
    rw [LinearMap.mem_ker.mp (hf hw),smul_zero]
  have eq : B ⊔ Submodule.span K {q} = D := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le (base_le _ _) ((Submodule.span_singleton_le_iff_mem _ _).mpr hq))
    rw [Submodule.finrank_sup_span_singleton qn,dd,db]
  refine ⟨⟨q,hq,σ,one,zero,?_⟩,dd.le.trans (by decide)⟩
  intro w hw
  obtain ⟨x,hx,t,ht,rfl⟩ := Submodule.mem_sup.mp (eq.ge hw)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [map_add,map_smul,one,LinearMap.mem_ker.mp (zero hx),zero_add,smul_eq_mul,
    mul_one,add_sub_cancel_right]
  exact hx

theorem mixed_member {z : fullZ a η} (hz : z ∈ (contract a η θ).ker) (v : V K) :
    words a θ v * z.val ∈ (dualTest a η).ker := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro x
  change rowLinearEquiv (gammaOut a (words a η u * (words a θ v * z.val))) x = 0
  rw [mul_left_comm,← beta_realize]
  change rowLinearEquiv (gammaOut a
    (a.toCoefficients.alpha (vecMulVec θ v) * a.toCoefficients.beta (realize a η z u))) x = 0
  rw [gammaOut_mul,mul_vecMulVec,retained_zero hz u,zero_vecMulVec,map_zero,LinearMap.zero_apply]

namespace Gap
variable (G : Gap a η)

def ℓ (θ : V K) (y : I → K) : Dual K (V K) :=
  G.σ.comp ((LinearMap.mulRight K y).comp (words a θ))

theorem clean {z : fullZ a η} (hz : z ∈ (contract a η θ).ker) {u : V K}
    (zero : G.ℓ θ z.val u = 0) : words a θ u * z.val ∈ B0 a η := by
  have e := G.remove _ (mixed_member hz u)
  rw [show G.σ (words a θ u * z.val) = 0 from zero,zero_smul,sub_zero] at e
  exact e

theorem clean_zero {z : fullZ a η} (hz : z ∈ (contract a η θ).ker) {u : V K}
    (_zero : G.ℓ θ z.val u = 0) (B : M4 K)
    (e : a.toCoefficients.beta B = words a θ u * z.val) : B *ᵥ θ = 0 := by
  by_cases un : u = 0
  · rw [un,map_zero,zero_mul] at e
    rw [a.beta_injective (e.trans (map_zero _).symm),zero_mulVec]
  let l := G.ℓ θ z.val
  have many : ¬ l.ker ≤ Submodule.span K {u} := by
    intro h
    have le := Submodule.finrank_mono h
    have cap := l.range.finrank_le
    have dim := l.finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at dim
    rw [finrank_span_singleton un] at le
    rw [finrank_self] at cap
    omega
  obtain ⟨v,hv,out⟩ := Set.not_subset.mp many
  obtain ⟨p,hp,hpu⟩ := unit_separate v u out
  obtain ⟨C,_,ec⟩ := G.clean hz hv
  have cross : vecMulVec (B *ᵥ θ) v = vecMulVec (C *ᵥ θ) u := by
    rw [← mul_vecMulVec,← mul_vecMulVec,← gammaOut_mul a,← gammaOut_mul a,e,ec]
    exact congrArg (gammaOut a) (mul_left_comm _ _ _)
  have t := congrArg (fun M => M *ᵥ p) cross
  simpa only [vecMulVec_mulVec,(dotProduct_comm v p).trans hp,
    (dotProduct_comm u p).trans hpu,op_smul_eq_smul,one_smul,zero_smul] using t

theorem incidence (A : Scene a η) {z : fullZ a η} (hz : z ∈ (contract a η θ).ker)
    (out : θ ∉ Submodule.span K {η}) (zn : z ≠ 0)
    (zero : G.ℓ θ z.val = 0) : Incidence a η θ z.val := by
  refine ⟨out,fun e => zn (Subtype.ext e),conductor_le_of_one_mem _ _ A.prep.h1 z.property,?_⟩
  rintro ⟨u,v⟩
  change (words a η u + words a θ v) * z.val ∈ _
  rw [add_mul]
  apply Submodule.add_mem
  · apply both_mem _ (mem_conductor.mp z.property _ (words_mem _ _ _))
    intro B hb
    rw [a.beta_injective (hb.trans (beta_realize a η z u).symm)]
    exact retained_zero hz u
  have zv : G.ℓ θ z.val v = 0 := DFunLike.congr_fun zero _
  exact both_mem _ (G.clean hz zv) (G.clean_zero hz zv)

end Gap

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Gap.incidence
