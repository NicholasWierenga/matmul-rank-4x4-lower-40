module

public import NoSettled

@[expose] public section

/-! Narrowing the open set preserves the hypotheses. At least
three full column maps are necessary by the pencil bound. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

variable {T : Set (V K)}

theorem mapped_full (a : Square K I) (η f : V K) :
    (fullMaps a η).map (restrict f) ≤ projectedMaps a η f := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  exact projected_in (to_atZ a η f hz) y

namespace Setting
variable (A : Setting a η S v)
include A

theorem narrow (op : OpenLine K T) (live : T.Nonempty) (sub : T ⊆ S) :
    Setting a η T v :=
  ⟨⟨A.window.prep,op,live,fun f h => A.window.center f (sub h),
    fun f h => A.window.dim f (sub h)⟩,A.core,fun f h => A.good f (sub h)⟩

theorem narrow_one (one : finrank K (defects a η S v) = 1)
    (op : OpenLine K T) (live : T.Nonempty) (sub : T ⊆ S) :
    finrank K (defects a η T v) = 1 :=
  le_antisymm ((Submodule.finrank_mono (values_mono sub)).trans_eq one) (A.narrow op live sub).positive

theorem lower_three [IsAlgClosed K] : 3 ≤ finrank K (fullMaps a η) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra! low
  have small : finrank K D ≤ 2 := Nat.le_of_lt_succ low
  have regular (u : V K) (un : u ≠ 0) : Function.Injective (evalAt D u) := by
    have dim := (evalAt D u).finrank_range_add_finrank_ker
    have high : 2 ≤ finrank K (evalAt D u).range := two_at A un
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.finrank_eq_zero.mp (by omega)
  have nd : ∀ u x, D.subtype.flip u x = 0 → u = 0 ∨ x = 0 := by
    intro u x e
    by_cases un : u = 0
    · exact Or.inl un
    exact Or.inr (regular u un (e.trans (map_zero (evalAt D u)).symm))
  have lim := finrank_right_le_one_of_nonsingular_bilinear
    (K:=K) (T:=V K) (U:=D) (V:=V K) rfl D.subtype.flip nd
  obtain ⟨u,un⟩ := exists_ne (0 : V K)
  exact (by decide : ¬(2:ℕ) ≤ 1) ((two_at A un).trans ((evalAt D u).finrank_range_le.trans lim))

end Setting
end
end High39.Last
