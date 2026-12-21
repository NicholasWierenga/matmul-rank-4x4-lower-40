module

public import FiveRequired

@[expose] public section

/-! On an entire plane, it costs one more physical contraction
to keep evaluation rank at most one. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (R : Test K)
variable (P : Submodule K (P3 K)) (dp : finrank K P = 2)
include dp

theorem vanish_one (fr : Frame a η J R) (hd : finrank K (projected a η J) ≤ 5) :
    ∃ u ∈ P, u ≠ 0 ∧
      25 + 3 * finrank K (evalH a η J u).ker ≤ finrank K (restricted a η J) := by
  have h := line_kernel_small a η J fr.hη fr.hreg R fr.hR fr.hnz
    (restricted a η J) (member a η J)
  rw [Fintype.card_fin] at h
  obtain ⟨i,out⟩ := outside_one a η J _ hd h 0
  let g := ((LinearMap.proj i).comp (word a η J)).domRestrict P
  have hn : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self,dp];decide)
  obtain ⟨u,hu,un⟩ := g.ker.ne_bot_iff.mp hn
  have live : u.val ≠ 0 := fun e => un (Subtype.ext e)
  have mem : contraction a η J i ∈ vanished a η J u.val := by
    refine ⟨member a η J i,?_⟩
    apply LinearMap.mem_ker.mpr
    rw [contraction_row,show word a η J u.val i = 0 from hu,zero_smul]
  have extra : (vanished a η J u.val ⊓ negligible η (projected a η J)) <
      vanished a η J u.val := by
    apply lt_of_le_not_ge inf_le_left
    exact fun e => out (Submodule.mem_sup_left (e mem).2)
  have lower := vanish_lower a η J R fr u.val
  have size := row_dimension a η J R fr u.val live
  have hi := lower.trans_lt (Submodule.finrank_lt_finrank_of_lt extra)
  refine ⟨u.val,u.property,live,?_⟩
  rw [← size]
  exact le_trans (by omega : 25 + 3 * finrank K (evalH a η J u.val).ker ≤
    16 + ((8 + 3 * finrank K (evalH a η J u.val).ker) + 1)) (Nat.add_le_add_left hi 16)

theorem expensive_plane [IsAlgClosed K] (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hd : 3 ≤ finrank K (D3 a η J))
    (dim : 4 ≤ finrank K (projected a η J))
    (small : ∀ u ∈ P, finrank K (evalH a η J u).range ≤ 1) :
    ∃ u : P3 K, u ≠ 0 ∧ Function.Surjective (evalH a η J u) := by
  have sum := extra_budget a η J R f rd hr
  have cap := (size_bound a η J rd.nonzero R rd.core hr).2.1
  have eq (u : P3 K) (hu : u ∈ P) :
      finrank K (projected a η J) ≤ 1 + finrank K (evalH a η J u).ker := by
    have z := (evalH a η J u).finrank_range_add_finrank_ker
    exact z.symm.le.trans (Nat.add_le_add_right (small u hu) _)
  have b : finrank K (projected a η J) ≤ 5 := by
    obtain ⟨u,hu,un⟩ := P.ne_bot_iff.mp (by intro e;rw [e,finrank_bot] at dp;omega)
    have high := row_cap _ _ _ _ rd.core u un
    have lo := eq _ hu
    omega
  obtain ⟨u,hu,_,cost⟩ := vanish_one a η J R P dp rd.core b
  have lo := eq _ hu
  have d3 : finrank K (Rank344.D a η) = 3 := by omega
  exact row_surjective _ _ _ _ _ rd hr d3 (if_maximal _ _ _ _ _ rd hr d3)

end
end Five39
