module

public import Incident39
public import LiveOutput39

@[expose] public section

/-! At six projected dimensions and five full dimensions,
the defect is one fixed line. A varying defect would require
sixteen independent outputs from at most fifteen dimensions. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


namespace Varying

theorem impossible [Infinite K] (A : Varying a η S v) : False := by
  let E := sat a η S v
  let L := lifted a η S v
  let T := enlarged a η E
  let G := gammaOut a
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,_,rn,_,_,live,_,rf,_⟩ := pair_of_units A.window A.size hf
  have small : finrank K (L.map G) ≤ 1 := (Submodule.finrank_mono (A.live_output live)).trans
    (A.rank_one hf rn ((dotProduct_comm _ _).trans rf))
  have cap : 16 + finrank K ↥(T ⊓ G.ker : Submodule K (I → K)) ≤ 2 * finrank K E :=
    lost_cap A.triples A.window.prep base_in A.proper.le A.near_sat (A.constant_parts A.proper)
      (fun i hi => False.elim ((by decide : ¬ (2:ℕ) ≤ 1) (hi.trans (A.one i))))
  have d := count_kernel G L
  have le := Submodule.finrank_mono (show L ⊓ G.ker ≤ T ⊓ G.ker from
    inf_le_inf_right _ A.include_base)
  have proper : finrank K E < finrank K L := Submodule.finrank_lt_finrank_of_lt A.proper
  have hi : finrank K L ≤ 16 := A.sixteen
  omega

end Varying

theorem Jump.constant_six [Infinite K] (A : Jump a η S 6 v) (hr : Fintype.card I = 39)
    (tr : Triples a η) : finrank K (defects a η S v) = 1 :=
  by_contra (fun ne => Varying.impossible (a:=a) (η:=η) (S:=S) (v:=v) ⟨A,hr,tr,ne⟩)

end
end Length39
#print axioms Length39.Jump.constant_six
