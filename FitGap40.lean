module

public import PairDefect40

@[expose] public section

/-! A linear family of maps that agrees with a diagonal on some
hyperplane admits a unique linear correction. Three hyperplanes
in dimension four meet nontrivially, which forces additivity. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


def columnWords (a : Square K I) : V K →ₗ[K] V K →ₗ[K] (I → K) :=
  (a.toCoefficients.alpha.compRight K).comp (vecMulVecBilin K K)

namespace Gap
variable (G : Gap a η)

def output : V K →ₗ[K] V K →ₗ[K] M4 K :=
  (((gammaOut a).comp (LinearMap.mulRight K G.q)).compRight K).comp (columnWords a)

def fits (θ s : V K) (l : Dual K (V K)) : Prop :=
  ∀ v, l v = 0 → G.output θ v = vecMulVec s v

theorem fit_exists {z : fullZ a η} (hz : z ∈ (contract a η θ).ker)
    (ln : G.ℓ θ z.val ≠ 0) : ∃ s, G.fits θ s (G.ℓ θ z.val) := by
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp ln
  let t := G.ℓ θ z.val w
  have tn : t ≠ 0 := hw
  let u := t⁻¹ • w
  have hu : G.ℓ θ z.val u = 1 := by
    rw [show u = t⁻¹ • w from rfl,map_smul]
    exact inv_mul_cancel₀ tn
  have mem := G.remove _ (mixed_member hz u)
  rw [show G.σ (words a θ u * z.val) = 1 from hu,one_smul] at mem
  obtain ⟨B,_,be⟩ := mem
  refine ⟨-(B *ᵥ θ),?_⟩
  intro v hv
  obtain ⟨C,_,ce⟩ := G.clean hz hv
  have kill := G.clean_zero hz hv C ce
  have cross : vecMulVec (B *ᵥ θ) v =
      vecMulVec (C *ᵥ θ) u - G.output θ v := by
    rw [← mul_vecMulVec,← mul_vecMulVec,← gammaOut_mul a,← gammaOut_mul a,be,ce,mul_sub,
      map_sub,mul_left_comm]
    rfl
  rw [kill,zero_vecMulVec,zero_sub] at cross
  rw [neg_vecMulVec,cross,neg_neg]

omit [Fintype I] in
theorem three_meet (l m n : Dual K (V K)) :
    ∃ u : V K, u ≠ 0 ∧ l u = 0 ∧ m u = 0 ∧ n u = 0 := by
  let T := l.prod (m.prod n)
  have ne : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod,Module.finrank_prod,finrank_self,show finrank K (V K) = 4 by simp [V]]
    decide)
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp ne
  have h := LinearMap.mem_ker.mp hu
  exact ⟨u,un,congrArg Prod.fst h,congrArg (fun t => t.2.1) h,congrArg (fun t => t.2.2) h⟩

omit [Fintype I] in
theorem vec_unique {s t v : V K} (vn : v ≠ 0) (h : vecMulVec s v = vecMulVec t v) :
    s = t := by
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ vn
  have h' := congrArg (fun M => M *ᵥ p) h
  simpa only [vecMulVec_mulVec,(dotProduct_comm v p).trans hp,op_smul_eq_smul,one_smul] using h'

theorem fit_unique {l m : Dual K (V K)} {s t : V K}
    (hs : G.fits θ s l) (ht : G.fits θ t m) : s = t := by
  obtain ⟨v,vn,hv,kv,_⟩ := three_meet l m 0
  exact vec_unique vn ((hs v hv).symm.trans (ht v kv))

theorem fit_linear (U : Submodule K (V K))
    (all : ∀ θ ∈ U, ∃ s l, G.fits θ s l) :
    ∃ B : Module.End K (V K), ∀ θ ∈ U, ∀ s l, G.fits θ s l → B θ = s := by
  choose s l good using fun x : U => all x.val x.property
  let A : U →ₗ[K] V K :=
    { toFun := s
      map_add' := by
        intro x y
        obtain ⟨v,vn,hv,hx,hy⟩ := three_meet (l (x+y)) (l x) (l y)
        apply vec_unique vn
        rw [← good _ v hv,Submodule.coe_add,map_add,LinearMap.add_apply,
          good x v hx,good y v hy,add_vecMulVec]
      map_smul' := by
        intro c x
        obtain ⟨v,vn,hv,hx,_⟩ := three_meet (l (c • x)) (l x) 0
        apply vec_unique vn
        rw [← good _ v hv,Submodule.coe_smul,map_smul,LinearMap.smul_apply,
          good x v hx,smul_vecMulVec]
        rfl }
  obtain ⟨B,hB⟩ := A.exists_extend
  refine ⟨B,?_⟩
  intro θ hθ w k hw
  exact (DFunLike.congr_fun hB ⟨θ,hθ⟩).trans (G.fit_unique (good ⟨θ,hθ⟩) hw)

def adjusted (B : Module.End K (V K)) : V K →ₗ[K] V K →ₗ[K] M4 K :=
  G.output - (vecMulVecBilin K K).comp B

end Gap

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Gap.fit_linear
