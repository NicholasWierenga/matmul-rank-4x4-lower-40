module

public import MultiRestore344
public import Dark344
public import PairGroups344

@[expose] public section

/-! Three overlapping supports. Equality requires exactly two common
labels and four additional labels on each support. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}


theorem projection_union (G J : Set I) (T : Right (K:=K)) :
    finrank K (projectBeta a (G ∪ J) T).range ≤ finrank K (projectBeta a G T).range +
      finrank K (projectBeta a J T).range := by
  let f := projectBeta a (G ∪ J) T
  let g := projectBeta a G T
  let h := projectBeta a J T
  have sub : g.ker ⊓ h.ker ≤ f.ker := by
    intro B hb
    rw [LinearMap.mem_ker]
    funext i
    rcases i.property with e|e
    · exact congrFun (LinearMap.mem_ker.mp hb.1) ⟨i.val,e⟩
    exact congrFun (LinearMap.mem_ker.mp hb.2) ⟨i.val,e⟩
  have d := Submodule.finrank_mono sub
  have e := Submodule.finrank_sup_add_finrank_inf_eq g.ker h.ker
  have k := (g.ker ⊔ h.ker : Submodule K (Left (K:=K))).finrank_le
  have x := f.finrank_range_add_finrank_ker
  have y := g.finrank_range_add_finrank_ker
  have z := h.finrank_range_add_finrank_ker
  change finrank K f.range ≤ finrank K g.range + finrank K h.range
  omega

theorem sets_sharp (A B C S : Set I) (da : 6 ≤ A.ncard) (db : 6 ≤ B.ncard)
    (dc : 6 ≤ C.ncard) (ds : S.ncard ≤ 2)
    (hab : A ∩ B ⊆ S) (hac : A ∩ C ⊆ S) (hbc : B ∩ C ⊆ S)
    (high : (A ∪ B ∪ C).ncard ≤ 14) :
    S.ncard = 2 ∧ S ⊆ A ∧ S ⊆ B ∧ S ⊆ C ∧ A.ncard = 6 ∧ B.ncard = 6 ∧ C.ncard = 6 := by
  have sub : (A ∪ B) ∩ C ⊆ S := by
    rintro i ⟨hi,hc⟩
    exact hi.elim (fun x => hac ⟨x,hc⟩) (fun x => hbc ⟨x,hc⟩)
  have d := Set.ncard_le_ncard hab
  have e := Set.ncard_le_ncard sub
  have f := Set.ncard_union_add_ncard_inter A B
  have g := Set.ncard_union_add_ncard_inter (A ∪ B) C
  have ab := Set.eq_of_subset_of_ncard_le hab (by omega)
  have abc := Set.eq_of_subset_of_ncard_le sub (by omega)
  exact ⟨by omega,ab.ge.trans Set.inter_subset_left,ab.ge.trans Set.inter_subset_right,
    abc.ge.trans Set.inter_subset_right,by omega,by omega,by omega⟩

variable {H : Submodule K (Three K)} {b : V K} {E : Basis3 K} (D : Triad a η H b E)
    [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)
include D hr n z safe

theorem tight_groups :
    (dark a η H).ncard = 2 ∧ ∀ j, dark a η H ⊆ group a E b j ∧ (group a E b j).ncard = 6 := by
  let L := Submodule.span K {b}
  let G := group a E b
  let S := G 0 ∪ G 1 ∪ G 2
  let T := includeRow L
  have r (j) : finrank K (projectBeta a (G j) T).range ≤ 1 := group_rank D hr n z safe j
  have d := projection_union (a:=a) (G 0 ∪ G 1) (G 2) T
  have e := projection_union (a:=a) (G 0) (G 1) T
  have l := restore_many a S T (projectRow L) hr (chart_id L (finrank_span_singleton D.bn)).1
  have high : S.ncard ≤ 14 := by
    have x := r 0
    have y := r 1
    have w := r 2
    unfold S at l ⊢
    omega
  have cnt := group_count D hr n
  have dis := overlap_dark D hr n z safe
  obtain ⟨two,ha,hb,hc,na,nb,nc⟩ := sets_sharp (G 0) (G 1) (G 2) (dark a η H)
    (cnt _) (cnt _) (cnt _) (dark_size D hr n z)
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 1 2 (by decide)) high
  refine ⟨two,?_⟩
  intro j
  fin_cases j
  · exact ⟨ha,na⟩
  · exact ⟨hb,nb⟩
  exact ⟨hc,nc⟩

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.tight_groups

