module

public import RegularKernel40

@[expose] public section

/-! At a singular direction of rank one the entire physical column is present. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


namespace CyclicAction
variable (T : CyclicAction a η r) {b v : V K}

theorem rank_one_action (_vn : v ≠ 0) (line : (T.P.flip b).ker = Submodule.span K {v}) :
    ∀ d, T.P v d ∈ Submodule.span K {T.τ v} := by
  intro d
  have sub := T.inside (T.ker_stable b) (line.ge (Submodule.mem_span_singleton_self _)) d
  rw [line] at sub
  obtain ⟨x,hx,h⟩ := sub
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact Submodule.mem_span_singleton.mpr ⟨k,by rw [← map_smul];exact h⟩

theorem rank_one_column (vn : v ≠ 0) (line : (T.P.flip b).ker = Submodule.span K {v}) :
    ∃ p : V K, p ≠ 0 ∧ ∀ t, T.P v t = (t ⬝ᵥ p) • T.τ v := by
  have nz := (map_ne_zero_iff T.τ T.τ.injective).mpr vn
  obtain ⟨h,one⟩ := exists_dotProduct_eq_one _ nz
  let R := (dotProductBilin K K h).comp (T.P v)
  let p := (dotProductEquiv K (Fin 4)).symm R
  have act (t) : T.P v t = (t ⬝ᵥ p) • T.τ v := by
    have eq : p ⬝ᵥ t = h ⬝ᵥ T.P v t := DFunLike.congr_fun
      ((dotProductEquiv K (Fin 4)).apply_symm_apply R) t
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (T.rank_one_action vn line t)
    rw [dotProduct_comm t p,eq,← hk,dotProduct_smul,one,smul_eq_mul,mul_one]
  refine ⟨p,?_,act⟩
  intro z
  have e := act (T.τ r)
  rw [T.exchange,T.unit,z,dotProduct_zero,zero_smul] at e
  exact nz e

theorem column_onto (p : Prepared a η) (dz : finrank K (fullZ a η) = 3)
    (vn : v ≠ 0) (line : (T.P.flip b).ker = Submodule.span K {v}) :
    ∃ u : V K, u ≠ 0 ∧ ∀ i, words a η v i = 0 → a.V i *ᵥ u ∈ Submodule.span K {η} := by
  obtain ⟨u,un,prop⟩ := T.rank_one_column vn line
  let F := coordinateHyperplane η
  let Y := response a η r (T.τ v)
  have eq (z : fullZ a η) : realize a η z v = vecMulVec u (Y z) := by
    apply rowLinearEquiv.injective
    apply LinearMap.ext
    intro t
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
      vecMul_vecMulVec,← T.toFullAction.table,prop,smul_vecMul]
    rfl
  have inj : Function.Injective Y := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have e := beta_realize a η z v
    rw [eq,hz,vecMulVec_zero,map_zero] at e
    have nz : words a η v ≠ 0 :=
      fun h => vn (words_injective _ _ p.hη (h.trans (map_zero _).symm))
    exact Subtype.ext ((p.hnz _ (words_mem _ _ v) _ (conductor_le_of_one_mem _ _ p.h1 z.property)
      e.symm).resolve_left nz)
  have into : Y.range ≤ F := by
    rintro _ ⟨z,rfl⟩
    exact (mem_matricesInto _ _).mp (realize_mem a η z r) ⟨T.τ v,rfl⟩
  have all := Submodule.eq_of_le_of_finrank_le into
    (by rw [LinearMap.finrank_range_of_inj inj,dz];exact (Nat.add_right_cancel (hyper_dim _ p.hη)).le)
  refine ⟨u,un,?_⟩
  intro i hi
  rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
  intro h hh
  obtain ⟨z,rfl⟩ := all.ge (show h ∈ F from hh η (Submodule.mem_span_singleton_self _))
  have e := congrFun (beta_realize a η z v) i
  rw [eq,Pi.mul_apply,hi,zero_mul] at e
  change trace (a.V i * vecMulVec u (Y z)) = 0 at e
  rw [mul_vecMulVec,trace_vecMulVec] at e
  exact (dotProduct_comm _ _).trans e

end CyclicAction

end
end Length39.Three

#print axioms Length39.Three.CyclicAction.column_onto

