module

public import JumpDual40

@[expose] public section

/-! The canonical adjustment of the extra dual-kernel word and its space of diagonal directions. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Section Length39.Projected High39.Tests
variable {θ : V K}

abbrev axes (G : Gap a η) := (G.adjusted G.recover).ker

theorem axes_proper (G : Gap a η) (A : Scene a η) : axes G ≠ ⊤ := by
  intro e
  let B := G.recover.toMatrix'
  have output (θ v : V K) :
      gammaOut a (a.toCoefficients.alpha (vecMulVec θ v) * G.q) = B * vecMulVec θ v := by
    rw [mul_vecMulVec,show B *ᵥ θ = G.recover θ from LinearMap.toMatrix'_mulVec _ _]
    exact sub_eq_zero.mp (DFunLike.congr_fun (LinearMap.mem_ker.mp (show θ ∈ axes G from e.ge trivial)) v)
  have be : B *ᵥ η = 0 := by
    have zero (v : V K) : vecMulVec (B *ᵥ η) v = 0 := by
      rw [← mul_vecMulVec,← output]
      apply rowLinearEquiv.injective
      rw [map_zero]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp G.mem) v
    obtain ⟨v,vn⟩ := exists_ne (0 : V K)
    exact ((outerProduct_eq_zero_iff _ _).mp (zero v)).resolve_right vn
  have base : a.toCoefficients.beta B ∈ B0 a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨x,rfl⟩
    change η ⬝ᵥ (x ᵥ* B) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,be,dotProduct_zero]
  have z : G.q - a.toCoefficients.beta B = 0 := by
    apply no_relation (a:=a) A.size
    intro C
    have sum : C = ∑ i, vecMulVec (fun j => C j i) (Pi.single i 1) := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
    rw [sum,map_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_sub,map_sub,output,gammaOut_mul,sub_self]
  exact one_ne_zero (G.one.symm.trans (LinearMap.mem_ker.mp (G.zero ((sub_eq_zero.mp z).symm ▸ base))))

def normalized (G : Gap a η) :=
  G.q - a.toCoefficients.beta (LinearMap.toMatrix' G.recover)

theorem normalized_value (G : Gap a η) (h : θ ∈ axes G) (v : V K) :
    gammaOut a (words a θ v * normalized G) = 0 := by
  change gammaOut a (a.toCoefficients.alpha (vecMulVec θ v) * (G.q -
    a.toCoefficients.beta (LinearMap.toMatrix' G.recover))) = 0
  rw [mul_sub,map_sub,gammaOut_mul,mul_vecMulVec,LinearMap.toMatrix'_mulVec]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp h) v

theorem normalized_eq (G : Gap a η) : G.q - normalized G ∈ B0 a η := by
  unfold normalized
  rw [sub_sub_cancel]
  refine ⟨_,Twins.into ?_,rfl⟩
  rw [LinearMap.toMatrix'_mulVec]
  have e : G.output η (Pi.single 0 1) = 0 := by
    apply rowLinearEquiv.injective
    rw [map_zero]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp G.mem) _
  change G.output η (Pi.single 0 1) *ᵥ Pi.single 0 1 = 0
  rw [e,zero_mulVec]

theorem normalized_word (G : Gap a η) (z : I → K) (hz : z ∈ (dualTest a η).ker) :
    z - G.σ z • normalized G ∈ B0 a η := by
  have m := (B0 a η).add_mem (G.remove z hz)
    ((B0 a η).smul_mem (G.σ z) (normalized_eq G))
  rwa [smul_sub,sub_add_sub_cancel] at m

theorem full_read (a : Square K I) (η : V K) (F : Maps K) (hF : F ∈ fullMaps a η) (v : V K) :
    ∃ y : I → K, ∀ u, gammaOut a (words a η u * y) = vecMulVec (F u) v := by
  induction hF using Submodule.span_induction with
  | mem G h =>
    obtain ⟨z,hz,b,rfl⟩ := h
    refine ⟨words a b v * z,?_⟩
    intro u
    change gammaOut a (words a η u * (a.toCoefficients.alpha (vecMulVec b v) * z)) =
      vecMulVec (realize a η ⟨z,hz⟩ u *ᵥ b) v
    rw [mul_left_comm,← show a.toCoefficients.beta (realize a η ⟨z,hz⟩ u) =
      words a η u * z from beta_realize _ _ _ _,gammaOut_mul,mul_vecMulVec]
  | zero =>
    exact ⟨0,fun u => by rw [mul_zero,map_zero,LinearMap.zero_apply,zero_vecMulVec]⟩
  | add F G _ _ hf hg =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,fun u => by rw [mul_add,map_add,hx,hy,LinearMap.add_apply,add_vecMulVec]⟩
  | smul t F _ hf =>
    obtain ⟨x,hx⟩ := hf
    exact ⟨t • x,fun u => by rw [mul_smul_comm,map_smul,hx,LinearMap.smul_apply,smul_vecMulVec]⟩

end
end Length39.Four
