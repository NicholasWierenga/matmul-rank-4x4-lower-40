module

public import AtMostSix39

@[expose] public section

/-! Any three-coordinate agreement with a two-dimensional
space lifts to agreement on every coordinate simultaneously. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Growth
variable {v : V K}

def ThreeMatches (D : Submodule K (I → K)) (x : I → K) : Prop :=
  ∀ i j k : I, ∃ y ∈ D, y i = x i ∧ y j = x j ∧ y k = x k

theorem detect_one (D : Submodule K (I → K)) (small : finrank K D ≤ 1) (i : I) :
    ∃ j : I, ∀ x ∈ D, x j = 0 → x = 0 := by
  by_cases z : D = ⊥
  · exact ⟨i,fun _ hx _ => z.le hx⟩
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp z
  obtain ⟨j,hj⟩ := Function.ne_iff.mp yn
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    (small.trans_eq (finrank_span_singleton yn).symm)
  refine ⟨j,?_⟩
  intro x hx h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (line.ge hx)
  have e : c * y j = 0 := h
  rw [(mul_eq_zero.mp e).resolve_right hj,zero_smul]

theorem match_two {D : Submodule K (I → K)} {x : I → K} (small : finrank K D ≤ 2)
    (all : ThreeMatches D x) : x ∈ D := by
  by_cases zero : D = ⊥
  · have eq : x = 0 := by
      funext i
      obtain ⟨y,hy,e,_⟩ := all i i i
      exact e.symm.trans (congrFun (show y = 0 from zero.le hy) i)
    exact eq.symm ▸ D.zero_mem
  obtain ⟨y,hy,yn⟩ := (Submodule.ne_bot_iff _).mp zero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp yn
  let E := D ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have lt : E < D := lt_of_le_not_ge inf_le_left (fun h => hi (h hy).2)
  have cap := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨j,hj⟩ := detect_one E (by omega) i
  obtain ⟨z,hz,zi,zj,_⟩ := all i j j
  have eq : z = x := by
    funext k
    obtain ⟨w,hw,wi,wj,wk⟩ := all i j k
    have h : z-w ∈ E := ⟨D.sub_mem hz hw,sub_eq_zero.mpr (zi.trans wi.symm)⟩
    have he := hj _ h (sub_eq_zero.mpr (zj.trans wj.symm))
    exact (congrFun (sub_eq_zero.mp he) k).trans wk
  exact eq ▸ hz

open scoped Classical
theorem triple_projection (tr : Triples a η) (G : Set I) (B : M4 K) :
    ThreeMatches ((B0 a η).map (coordinateProjection K G))
      (coordinateProjection K G (a.toCoefficients.beta B)) := by
  intro i j k
  obtain ⟨y,hy,hi,hj,hk⟩ := tr i j k B
  exact ⟨_,⟨y,hy,rfl⟩,by simp [Set.indicator_apply,hi],by simp [Set.indicator_apply,hj],by simp [Set.indicator_apply,hk]⟩

end
end Length39
