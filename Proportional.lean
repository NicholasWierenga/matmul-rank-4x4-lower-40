module

public import InactiveCount
public import MatrixFiber

@[expose] public section

/-! Testing by rank-one maps turns a common scalar equation on
matrix tests into proportionality of the contracted coefficient maps. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

theorem eval_rank_one (v : V K) (i : I) (φ : Dual K (P3 K)) (g : coordinateHyperplane η) :
    a.toCoefficients.beta (T.matrixAt v (φ.smulRight g)) i = φ (T.Q v (middle a η i g)) := by
  let x := (dotProductEquiv K (Fin 4)).symm (φ.comp (T.Q v))
  have eval (p : V K) : p ⬝ᵥ x = φ (T.Q v p) :=
    (dotProduct_comm _ _).trans
      (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply (φ.comp (T.Q v))) p)
  have eq : T.matrixAt v (φ.smulRight g) = vecMulVec x g.val := by
    apply rowLinearEquiv.injective
    apply LinearMap.ext
    intro p
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
      T.matrix_row,vecMul_vecMulVec,eval]
    rfl
  rw [eq]
  change a.rotate.toCoefficients.alpha (hyperplaneInput x g.val).val i = _
  rw [Coefficients.alpha_hyperplaneInput_apply,dotProduct_mulVec]
  exact eval _

def scalarTest (i : I) (v : V K) : Dual K (InputSpace η) :=
  (LinearMap.proj i).comp (a.toCoefficients.beta.comp (T.matrixAt v))

theorem proportional (i j : I) (u v : V K) (c : K)
    (e : T.scalarTest i u = c • T.scalarTest j v) :
    ∀ g : coordinateHyperplane η, T.Q u (middle a η i g) = c • T.Q v (middle a η j g) := by
  intro g
  funext k
  let φ : Dual K (P3 K) := LinearMap.proj k
  have h := DFunLike.congr_fun e (φ.smulRight g)
  change a.toCoefficients.beta (T.matrixAt u (φ.smulRight g)) i =
    c • a.toCoefficients.beta (T.matrixAt v (φ.smulRight g)) j at h
  rw [T.eval_rank_one,T.eval_rank_one] at h
  exact h

end TripleRead

omit [Fintype I] in
theorem tests_proportional {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (G : Submodule K X) (hi : finrank K X ≤ finrank K G + 1)
    (F H : Dual K X) (nz : H ≠ 0) (fg : G ≤ F.ker) (hg : G ≤ H.ker) :
    ∃ c : K, F = c • H := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp nz
  have hn : H x ≠ 0 := hx
  have out : x ∉ G := fun h => hn (hg h)
  have eq : G ⊔ Submodule.span K {x} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _)
      (by rw [Submodule.finrank_sup_span_singleton out];exact hi)
  let c := F x / H x
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp
    (eq.ge (show y ∈ (⊤ : Submodule K X) from trivial))
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hq
  rw [LinearMap.smul_apply,map_add,map_add,LinearMap.mem_ker.mp (fg hp),
    LinearMap.mem_ker.mp (hg hp),zero_add,zero_add,map_smul,map_smul,smul_comm c r,
    show c • H x = F x from div_mul_cancel₀ _ hn]

end
end Five39
