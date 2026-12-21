module

public import WideChart

@[expose] public section

/-! The dual physical span contains the multiplication tests and
has dimension at most 26 at length 38. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev Double (K : Type*) [Field K] := V K →ₗ[K] V K →ₗ[K] V K

def gammaOut (a : Square K I) : (I → K) →ₗ[K] M4 K :=
  Fintype.linearCombination K a.W

def dualTest (a : Square K I) (η : V K) : (I → K) →ₗ[K] Double K where
  toFun y := (rowLinearEquiv.toLinearMap.comp (gammaOut a)).comp
    ((LinearMap.mulRight K y).comp (words a η))
  map_add' := by
    intro y z
    apply LinearMap.ext
    intro v
    change rowLinearEquiv (gammaOut a (words a η v * (y+z))) =
      rowLinearEquiv (gammaOut a (words a η v * y)) + rowLinearEquiv (gammaOut a (words a η v * z))
    rw [mul_add,map_add,map_add]
  map_smul' := by
    intro c y
    apply LinearMap.ext
    intro v
    change rowLinearEquiv (gammaOut a (words a η v * (c • y))) =
      c • rowLinearEquiv (gammaOut a (words a η v * y))
    rw [mul_smul_comm,map_smul,map_smul]

theorem gammaOut_mul (a : Square K I) (A B : M4 K) :
    gammaOut a (a.toCoefficients.alpha A * a.toCoefficients.beta B) = B * A := by
  rw [a.exact_formula,gammaOut,Fintype.linearCombination_apply]
  rfl

theorem from_beta (a : Square K I) (η : V K) (B : M4 K) (v x : V K) :
    dualTest a η (a.toCoefficients.beta B) v x = (x ⬝ᵥ (B *ᵥ η)) • v := by
  change rowLinearEquiv (gammaOut a (a.toCoefficients.alpha (vecMulVec η v) * a.toCoefficients.beta B)) x = _
  rw [gammaOut_mul,mul_vecMulVec,rowLinearEquiv_apply,vecMulLinear_apply,vecMul_vecMulVec]

theorem dual_upper (hη : η ≠ 0) (hr : Fintype.card I = 38) :
    finrank K (dualTest a η).range ≤ 26 := by
  have sub : B0 a η ≤ (dualTest a η).ker := by
    rintro _ ⟨B,hB,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    have h : η ⬝ᵥ (x ᵥ* B) = 0 := (mem_matricesInto _ _).mp hB ⟨x,rfl⟩
    rw [from_beta,dotProduct_mulVec,dotProduct_comm,h,zero_smul]
    rfl
  have le := Submodule.finrank_mono sub
  rw [B0,a.finrank_betaInto,Fintype.card_fin] at le
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,hr] at d
  have h := hyper_dim η hη
  omega

def diagonal (K : Type*) [Field K] : V K →ₗ[K] Double K :=
  { toFun := fun s =>
      { toFun := fun v => (dotProductBilin K K s).smulRight v
        map_add' := by intro v w;apply LinearMap.ext;intro x;exact smul_add (s ⬝ᵥ x) v w
        map_smul' := by intro c v;apply LinearMap.ext;intro x;exact smul_comm (s ⬝ᵥ x) c v }
    map_add' := by
      intro s t
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro x
      change ((s+t) ⬝ᵥ x) • v = (s ⬝ᵥ x) • v + (t ⬝ᵥ x) • v
      rw [add_dotProduct,add_smul]
    map_smul' := by
      intro c s
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro x
      change ((c • s) ⬝ᵥ x) • v = c • (s ⬝ᵥ x) • v
      rw [smul_dotProduct,smul_eq_mul,mul_smul] }

theorem diagonal_mem (hη : η ≠ 0) (s : V K) :
    diagonal K s ∈ (dualTest a η).range := by
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ hη
  refine ⟨a.toCoefficients.beta (vecMulVec s g),?_⟩
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  rw [from_beta,vecMulVec_mulVec,op_smul_eq_smul,hg,one_smul,dotProduct_comm]
  rfl

end
end High39
