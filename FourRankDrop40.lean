module

public import VariableFour40
public import PencilFaithful40

@[expose] public section

/-! A projected system of at most four physical maps has an evaluation of rank at most two. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Tests
variable {J : Chart K} {R : Test K} {n : ℕ}

theorem wide_budget [IsAlgClosed K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (hz : finrank K (Z3 a η J) ≤ 4)
    (cap : HighRows a η J) (free : NoBlocked a η J) : False := by
  have low := symmetric_limit (family a η J) (by simp [P3]) (by simp [V]) cap free
    (Projection44.H a η J) (joint a η J rd.core.hη)
    (pencil a η J).range (pencil_into a η J) (pencil_sym a η J rd.core.hη)
  rw [LinearMap.finrank_range_of_inj (Small.pencil_faithful rect rd hr hz)] at low
  have fr := rd.core
  have dim := (budget _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  omega

theorem evaluation_drop [IsAlgClosed K] (rect : RectBound K 3 33)
    (G : Window a η S n) (hr : Fintype.card I = 39) (small : n ≤ 4)
    (hf : f ∈ S) (four : finrank K (projectedMaps a η f) ≤ 4) :
    ∃ w : coordinateHyperplane f, w ≠ 0 ∧ 2 ≤ finrank K (rowQ a η f w).ker := by
  by_contra! h
  have high (w : coordinateHyperplane f) (wn : w ≠ 0) : finrank K (rowQ a η f w).ker ≤ 1 :=
    Nat.le_of_lt_succ (h w wn)
  obtain ⟨fn,c,J,R,_,rd,_⟩ := G.center f hf
  have rows : HighRows (a.rescale c) η J := by
    intro u un
    have hu : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
    refine (Submodule.finrank_mono (into_row fn rd u hu)).trans (high _ ?_)
    intro zero
    exact un (rows_inj _ _ rd.core.hR ((congrArg Subtype.val zero).trans J.vecMulLinear.map_zero.symm))
  have free : NoBlocked (a.rescale c) η J := by
    intro L dl all
    obtain ⟨b,hb,bn⟩ := L.ne_bot_iff.mp (by intro e;rw [e,finrank_bot] at dl;contradiction)
    apply Tests.no_common (K:=K) (X:=coordinateHyperplane f) (projectedMaps a η f)
      (Nat.add_right_cancel (hyper_dim _ fn)) four high b bn
    rintro ⟨w,hw⟩
    obtain ⟨u,rfl⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge hw
    exact into_row fn rd u hw (all u hb)
  have size := (projected_dimension _ _ _ _ _ _ rd fn).trans (G.dim _ hf)
  exact wide_budget rect rd hr (size.le.trans small) rows free

theorem projected_cap [Infinite K] (G : Window a η S 4) (hr : Fintype.card I = 39)
    (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0) :
    finrank K (rowQ a η f w).ker ≤ 2 := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units G hr hf
  have rn : w.val ≠ 0 := fun h => wn (Subtype.ext h)
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have bound := occupied G.prep (atZ a η f) rn live
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ w.property)
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ fp)
    (rowQ a η f w).ker (by
      intro z hz x hx
      apply blocked_matrix
      intro y
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨_,projected_in hz y⟩)
  rw [G.dim _ hf] at bound
  exact (show ∀ k : ℕ, 4 ≤ (4-k)*3 → k ≤ 2 by omega) _ bound

theorem rank_two_at_jump [IsAlgClosed K] (rect : RectBound K 3 33)
    (A : Data a η S 4) (small : finrank K (fullZ a η) < 4) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 4 ∧
        ∃ w : coordinateHyperplane f, w ≠ 0 ∧ finrank K (rowQ a η f w).ker = 2 := by
  obtain ⟨T,op,ne,sub,cap⟩ := Projected.jump_four A.win A.size small
  refine ⟨T,op,ne,sub,?_⟩
  intro f hf
  obtain ⟨w,wn,d⟩ := evaluation_drop rect A.win A.size le_rfl (sub hf) (cap f hf)
  exact ⟨cap f hf,w,wn,le_antisymm (projected_cap A.win A.size (sub hf) w wn) d⟩

end
end Length39.Four

#print axioms Length39.Four.rank_two_at_jump
