module

public import WideFive

@[expose] public section

/-! Evaluation coordinates on symmetrizers and the three-dimensional
hyperplane furnished by the first conductor. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

structure Corner (a : Square K I) (η : V K) (J : Chart K) (u : P3 K) : Prop where
  nz : η ≠ 0
  one : (1 : I → K) ∈ M3 a η J
  un : u ≠ 0
  d3 : finrank K (D3 a η J) = 3
  loss : no_plane a η J
  test : Function.Bijective (jRows a η J u)
  wide : ∀ v, v ≠ 0 → 2 ≤ finrank K (jRows a η J v).range

namespace Corner
variable (c : Corner a η J u)
include c

def coord : JJ a η J ≃ₗ[K] V K :=
  LinearEquiv.ofBijective (jRows a η J u) c.test

def op : P3 K →ₗ[K] End K (V K) where
  toFun v := (jRows a η J v).comp c.coord.symm.toLinearMap
  map_add' v w := by rw [map_add,LinearMap.add_comp]
  map_smul' t v := by rw [map_smul,LinearMap.smul_comp];rfl

theorem op_action (v : P3 K) (T : JJ a η J) :
    c.op v (T.val u) = T.val v := by
  change jRows a η J v (c.coord.symm (c.coord T)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem unit (x : V K) : c.op u x = x :=
  c.coord.apply_symm_apply _

theorem eval_action (v : P3 K) (T : projected a η J) :
    c.op v (evalH a η J u T) = evalH a η J v T := by
  rw [← eval_embH _ _ _ c.nz,← eval_embH _ _ _ c.nz]
  exact c.op_action v (embH a η J c.nz T)

theorem lift_action (v : P3 K) (d : D3 a η J) (x : V K) :
    c.op v (x ᵥ* first a η J d u) = x ᵥ* first a η J d v :=
  c.op_action v ⟨_,rowLift_mem a η J x d⟩

theorem second_action (v : P3 K) (z : Z3 a η J) (x : V K) :
    c.op v x ᵥ* second a η J z u = x ᵥ* second a η J z v := by
  obtain ⟨T,rfl⟩ := c.test.2 x
  change c.op v (T.val u) ᵥ* _ = _
  rw [op_action]
  exact congrArg Subtype.val (T.property z u v)

theorem wide_op (v : P3 K) (vn : v ≠ 0) : 2 ≤ finrank K (c.op v).range :=
  (c.wide v vn).trans (Submodule.finrank_mono (by
    rintro _ ⟨T,rfl⟩
    exact ⟨_,c.op_action v T⟩))

theorem eval_inj : Function.Injective (evalH a η J u) := by
  intro T T' e
  apply embH_inj _ _ _ c.nz
  apply c.test.1
  rwa [eval_embH,eval_embH]

abbrev base (a : Square K I) (η : V K) (J : Chart K) (u : P3 K) :=
  (evalH a η J u).comp ((Y a η J).flip u)

theorem base_inj : Function.Injective (base a η J u) := by
  have hk : finrank K (evalH a η J u).ker ≤ 1 := by
    rw [LinearMap.ker_eq_bot.mpr c.eval_inj,finrank_bot];decide
  exact c.eval_inj.comp (rank_injective a η J c.nz c.loss u hk)

theorem codim : finrank K (base a η J u).range + 1 = finrank K (V K) := by
  rw [LinearMap.finrank_range_of_inj c.base_inj,c.d3]
  simp [V]

theorem op_base (v : P3 K) (d : D3 a η J) :
    c.op v (base a η J u d) = evalH a η J u (Y a η J d v) := by
  change c.op v (evalH a η J u (Y a η J d u)) = _
  rw [eval_action,symY a η J c.nz]

theorem commute_base (v w : P3 K) (x : V K) (hx : x ∈ (base a η J u).range) :
    c.op v (c.op w x) = c.op w (c.op v x) := by
  obtain ⟨d,rfl⟩ := hx
  rw [op_base,op_base,eval_action,eval_action,symY a η J c.nz]

end Corner
end
end Five39
