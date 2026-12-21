module

public import OutputJump40

@[expose] public section

/-! The bound on defect values forces the lifted space into
the kernel of all dual tests. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Last.Setting
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
open scoped Classical


namespace Case
variable [Infinite K] (A : Case a η S v)
include A

theorem silent : lifted a η S v ≤ quiet a η := by
  by_contra bad
  obtain ⟨P,dP,hP⟩ := A.axis_step bad ⊥ (by rw [finrank_bot];decide)
  rw [finrank_bot] at dP
  obtain ⟨Q,dQ,hQ⟩ := A.axis_step bad P (by omega)
  obtain ⟨R,_,hR⟩ := A.axis_step bad Q (by omega)
  have h : along a η S v R ≤ lifted a η S v := fun _ hx => hx.1
  have lo := Submodule.finrank_mono (along_base (S:=S) (v:=v) A.window.prep ⊥)
  rw [b_dim _ _ A.window.prep.hη] at lo
  have p := Submodule.finrank_lt_finrank_of_lt hP
  have q := Submodule.finrank_lt_finrank_of_lt hQ
  have r := Submodule.finrank_lt_finrank_of_lt hR
  have cap := (Submodule.finrank_mono h).trans A.upper
  have two := A.at_most_two
  omega

theorem dual_six : finrank K (dualTest a η).range ≤ 26 := by
  let L := lifted a η S v
  have le : L ≤ (dualTest a η).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    change rowLinearEquiv (answer a η u x) = 0
    rw [quiet_iff.mp (A.silent hx) u,map_zero]
  have strict : B0 a η < L := by
    apply lt_of_le_not_ge base_in
    intro back
    obtain ⟨q,hq,qn⟩ := (defects a η S v).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp A.positive)
    obtain ⟨x,rfl⟩ := (B0 a η).mkQ_surjective q
    exact qn ((Submodule.Quotient.mk_eq_zero _).mpr (back hq))
  have cost := Submodule.finrank_lt_finrank_of_lt (lt_of_lt_of_le strict le)
  rw [b_dim _ _ A.window.prep.hη] at cost
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K)
    (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,A.hr] at h
  omega

end Case
end
end Length39.FiveJump
#print axioms Length39.FiveJump.Case.dual_six
