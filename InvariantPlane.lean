module

public import ColumnPlane

@[expose] public section

/-! The response plane is invariant under all induced maps.
A codimension-one family of full rows has image exactly that
plane away from the origin. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace TripleRead
variable (T : TripleRead a η r S) [IsAlgClosed K]

theorem complement : ∃ y : P3 K, y ∉ T.d.range ∧
    ∀ x : P3 K, ∃ z ∈ T.d.range, ∃ t : K, x = z + t • y := by
  have nt : ¬ (⊤ : Submodule K (P3 K)) ≤ T.d.range := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_top,T.plane_dimension,show finrank K (P3 K) = 3 by simp [P3]] at d
    contradiction
  obtain ⟨y,_,out⟩ := Set.not_subset.mp nt
  have e : T.d.range ⊔ Submodule.span K {y} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [Submodule.finrank_sup_span_singleton out,T.plane_dimension]
      simp [P3])
  refine ⟨y,out,?_⟩
  intro x
  obtain ⟨z,hz,w,hw,h⟩ := Submodule.mem_sup.mp
    (e.ge (show x ∈ (⊤ : Submodule K (P3 K)) from trivial))
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨_,hz,_,h.symm⟩

theorem hits : ∃ v, v ∈ T.d.ker ∧ v ≠ 0 ∧ (T.E v).range = T.d.range := by
  obtain ⟨y,_,all⟩ := T.complement
  have ne : ¬ T.d.ker ≤ Submodule.span K {r} := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_span_singleton T.root.rn] at d
    have t := T.d.finrank_range_add_finrank_ker
    rw [T.plane_dimension,show finrank K (V K) = 4 by simp [V]] at t
    omega
  obtain ⟨w,hw,wn⟩ := Set.not_subset.mp ne
  obtain ⟨z,hz,c,e⟩ := all (T.E w y)
  let v := w - c • r
  have vn : v ≠ 0 := fun h => wn (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h).symm⟩)
  have hv : v ∈ T.d.ker := T.d.ker.sub_mem hw (T.d.ker.smul_mem c (LinearMap.mem_ker.mpr T.unit))
  have hy : T.E v y ∈ T.d.range := by
    unfold v
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,e,
      show T.E r y = y from T.lift y,add_sub_cancel_right]
    exact hz
  refine ⟨v,hv,vn,Submodule.eq_of_le_of_finrank_le ?_
    (T.plane_dimension.le.trans (T.rank_E _ hv vn))⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨q,hq,t,rfl⟩ := all x
  rw [map_add,map_smul]
  exact T.d.range.add_mem (T.stable_d v hv hq) (T.d.range.smul_mem t hy)

theorem invariant (v : V K) : T.d.range ≤ T.d.range.comap (T.E v) := by
  obtain ⟨w,_,_,e⟩ := T.hits
  intro y hy
  obtain ⟨x,rfl⟩ := e.ge hy
  exact (T.d.range.sub_mem_iff_left (e.le (show T.E w (T.E v x) ∈ (T.E w).range from
    ⟨_,rfl⟩))).mp (T.comm_mod v w x)

theorem layer : ∃ W : Submodule K (V K), finrank K W = 3 ∧
    ∀ v ∈ W, v ≠ 0 → (T.Q v).range = T.d.range := by
  obtain ⟨y,yn,all⟩ := T.complement
  let ψ := T.d.range.mkQ.comp (T.E.flip y)
  have pn : ψ ≠ 0 := by
    intro e
    have h : T.E r y ∈ T.d.range :=
      (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun e r)
    exact yn ((show T.E r y = y from T.lift y) ▸ h)
  have d : finrank K ψ.range = 1 := by
    have low := Submodule.one_le_finrank_iff.mpr (show ψ.range ≠ ⊥ from
      fun he => pn (LinearMap.range_eq_bot.mp he))
    have high := ψ.range.finrank_le
    rw [Submodule.finrank_quotient,T.plane_dimension,show finrank K (P3 K) = 3 by simp [P3]] at high
    omega
  have dim := ψ.finrank_range_add_finrank_ker
  rw [d,show finrank K (V K) = 4 by simp [V]] at dim
  refine ⟨ψ.ker,by omega,?_⟩
  intro v hv vn
  have hy : T.E v y ∈ T.d.range := (Submodule.Quotient.mk_eq_zero _).mp hv
  apply Submodule.eq_of_le_of_finrank_le _ (T.plane_dimension.le.trans (T.rank _ vn))
  rintro _ ⟨x,rfl⟩
  obtain ⟨c,hc⟩ := T.adjust x
  have step : T.Q v x = T.E v (T.Q r x) + c • T.d v := by
    have h := congrArg (T.Q v) hc
    rw [map_add,map_smul] at h
    exact h.symm
  rw [step]
  obtain ⟨z,hz,t,ht⟩ := all (T.Q r x)
  rw [ht,map_add,map_smul]
  exact T.d.range.add_mem (T.d.range.add_mem (T.invariant v hz) (T.d.range.smul_mem t hy))
    (T.d.range.smul_mem c ⟨v,rfl⟩)

end TripleRead
end
end Five39
