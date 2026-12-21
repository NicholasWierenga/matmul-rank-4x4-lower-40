module

public import OpenConflict

@[expose] public section

/-! Whenever two incident charts disagree, every second test
on their intersection kills the full kernel line. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

variable [IsAlgClosed K]

theorem at_disagreement (D : Located a η f) (E : Located a η g)
    (ed : D.row = r) (ee : E.row = r) (fx : f ⬝ᵥ s = 0) (gx : g ⬝ᵥ s = 0)
    (different : D.ops s ≠ E.ops s) :
    s ∉ Submodule.span K {r} ∧
      ∀ w ∈ pairZ a η r s, T.l ᵥ* block a η w r = 0 := by
  have out : s ∉ Submodule.span K {r} := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    apply different
    apply LinearMap.ext
    intro x
    have de := D.ops_unit x
    have re := E.ops_unit x
    rw [ed] at de
    rw [ee] at re
    rw [← hc,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,de,re]
  have hp := D.pair s fx (by rwa [ed])
  have hq := E.pair s gx (by rwa [ee])
  rw [ed] at hp
  rw [ee] at hq
  obtain ⟨x,xn⟩ := not_forall.mp (mt (fun h => LinearMap.ext h) different)
  have he : D.ops s x - E.ops s x ∈ (T.Q r).ker := by
    rw [LinearMap.mem_ker,map_sub,T.act _ ed _ fx,T.act _ ee _ gx,sub_self]
  rw [T.ker] at he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have cn : c ≠ 0 := fun e => xn (sub_eq_zero.mp (by rw [← hc,e,zero_smul]))
  refine ⟨out,?_⟩
  intro w hw
  obtain ⟨hw1,hw2⟩ := (plane_mem _ _ _ _).mp hw
  have h : c • (T.l ᵥ* block a η w r) = 0 := by
    rw [← smul_vecMul,hc,sub_vecMul,hp _ hw1 hw2,hq _ hw1 hw2,sub_self]
  exact (smul_eq_zero.mp h).resolve_left cn

end TripleRead
end
end Five39
