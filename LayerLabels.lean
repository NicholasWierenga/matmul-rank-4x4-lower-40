module

public import BlockedSmall
public import InactiveCount

@[expose] public section

/-! Two independent rows in the layer are available at each
individual label. Their response kernels meet in at most a line. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

variable (W : Submodule K (V K)) (dw : finrank K W = 3)
  (layer : ∀ v ∈ W, v ≠ 0 → (T.Q v).range = T.d.range)

abbrev atLabel (a : Square K I) (η : V K) (W : Submodule K (V K)) (i : I) :=
  W ⊓ ((LinearMap.proj i).comp (words a η)).ker

include dw in
theorem label_low (a : Square K I) (η : V K) (i : I) :
    2 ≤ finrank K (atLabel a η W i) := by
  let l := (LinearMap.proj i).comp (words a η)
  have d := Submodule.finrank_sup_add_finrank_inf_eq W l.ker
  have b := (W ⊔ l.ker).finrank_le
  have h := l.finrank_range_add_finrank_ker
  have le := l.range.finrank_le
  rw [Module.finrank_self] at le
  change 2 ≤ finrank K ↥(W ⊓ l.ker : Submodule K (V K))
  omega

variable [IsAlgClosed K]
include dw layer
theorem line_bound (i : I) (L : Submodule K (V K))
    (kill : ∀ v ∈ W, words a η v i = 0 → L ≤ (T.Q v).ker) :
    finrank K L ≤ 1 := by
  let F := T.Q.domRestrict (atLabel a η W i)
  exact blocked_small (K:=K) (U:=atLabel a η W i) (X:=V K) (Y:=P3 K)
    F T.d.range (label_low W dw a η i) (by simp [V]) T.plane_dimension
    (fun u un => layer u.val u.property.1 (fun h => un (Subtype.ext h)))
    L (fun u => kill _ u.property.1 u.property.2)

variable (R : coordinateHyperplane η →ₗ[K] P3 K)
variable (prop : ∀ i v, v ∈ W → words a η v i = 0 →
  ∃ c : K, ∀ g, T.Q v (middle a η i g) = c • R g)
include prop

omit layer [IsAlgClosed K] in
theorem killed_label (i : I) :
    ∃ v ∈ W, v ≠ 0 ∧ (middle a η i).range ≤ (T.Q v).ker := by
  let F : atLabel a η W i →ₗ[K] coordinateHyperplane η →ₗ[K] P3 K :=
    { toFun := fun v => (T.Q v.val).comp (middle a η i)
      map_add' := by intro u v;rw [Submodule.coe_add,map_add,LinearMap.add_comp]
      map_smul' := by intro c u;rw [Submodule.coe_smul,map_smul,LinearMap.smul_comp];rfl }
  have inc : F.range ≤ Submodule.span K {R} := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨c,hc⟩ := prop i v.val v.property.1 v.property.2
    exact Submodule.mem_span_singleton.mpr ⟨c,LinearMap.ext (fun g => (hc g).symm)⟩
  have low := label_low W dw a η i
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=atLabel a η W i)
    (V₂:=coordinateHyperplane η →ₗ[K] P3 K) F
  have le := Submodule.finrank_mono inc
  have small : finrank K (Submodule.span K {R}) ≤ 1 := by
    by_cases h : R = 0
    · rw [h,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot]
      decide
    exact (finrank_span_singleton h).le
  have ne : F.ker ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at d
    omega
  obtain ⟨v,hv,vn⟩ := F.ker.ne_bot_iff.mp ne
  refine ⟨v.val,v.property.1,fun e => vn (Subtype.ext e),?_⟩
  rintro _ ⟨g,rfl⟩
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hv) g

theorem rank_limit (i : I) : finrank K (middle a η i).range ≤ 2 := by
  obtain ⟨v,hv,vn,sub⟩ := T.killed_label W dw R prop i
  have lo := Submodule.finrank_mono sub
  have h := (T.Q v).finrank_range_add_finrank_ker
  rw [layer v hv vn,T.plane_dimension,show finrank K (V K) = 4 by simp [V]] at h
  have eq : finrank K (T.Q v).ker = 2 := Nat.add_left_cancel h
  exact lo.trans eq.le

end TripleRead
end
end Five39
