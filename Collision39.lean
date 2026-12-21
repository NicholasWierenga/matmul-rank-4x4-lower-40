module

public import Ordinary39

@[expose] public section

/-! The two large ordinary quiet classes cannot coexist. The
union would have at least eight points on a single column plane. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


variable {E : Submodule K (I → K)}

theorem no_pair [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (q : E ≤ quiet a η) (live : ∀ i, active E i) (i j : I)
    (ci : High39.Last.Class a η (coordinateComponent E i))
    (cj : High39.Last.Class a η (coordinateComponent E j))
    (big : 4 ≤ (coordinateComponent E i).ncard)
    (big' : 4 ≤ (coordinateComponent E j).ncard) :
    coordinateComponent E i = coordinateComponent E j := by
  classical
  let G := coordinateComponent E i
  let T := coordinateComponent E j
  rcases coordinateComponent_eq_or_disjoint E i j with eq|dis
  · exact eq
  exfalso
  obtain ⟨pi,coli⟩ := ordinary prep hr ci q (component_ne (live i)) i (mem_coordinateComponent_self E i)
  obtain ⟨pj,colj⟩ := ordinary prep hr cj q (component_ne (live j)) j (mem_coordinateComponent_self E j)
  let L := Submodule.span K {pts a η i} ⊔ Submodule.span K {pts a η j}
  have d : finrank K L = 1 ∨ finrank K L = 2 := by
    by_cases mem : pts a η j ∈ Submodule.span K {pts a η i}
    · left
      rw [show L = Submodule.span K {pts a η i} from
        sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr mem),finrank_span_singleton pi]
    right
    unfold L
    rw [Submodule.finrank_sup_span_singleton mem,finrank_span_singleton pi]
  have col : ∀ k ∈ G ∪ T, (a.U k).transpose ∈ matricesInto (S:=Fin 4) L := by
    intro k hk
    apply (mem_matricesInto _ _).mpr
    rcases hk with h|h
    · exact ((mem_matricesInto _ _).mp (coli _ h)).trans le_sup_left
    exact ((mem_matricesInto _ _).mp (colj _ h)).trans le_sup_right
  have size : (G ∪ T).ncard ≤ 7 := by
    rcases d with d|d
    · exact (Length39.line_count a prep.hn hr.le _ _ d col).trans (by decide)
    exact Length39.plane_count a prep.hn hr.le _ _ d col
  rw [Set.ncard_union_eq dis] at size
  exact (by decide : ¬ (8:ℕ) ≤ 7) ((Nat.add_le_add big big').trans size)

theorem quiet_axis [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (q : E ≤ quiet a η) (live : ∀ i, active E i) :
    ∃ f : V K, f ≠ 0 ∧ ∀ i, High39.Last.Class a η (coordinateComponent E i) →
      4 ≤ (coordinateComponent E i).ncard → ∀ r : V K, f ⬝ᵥ r = 0 →
        ∀ j ∈ coordinateComponent E i, words a η r j = 0 := by
  by_cases ex : ∃ i, High39.Last.Class a η (coordinateComponent E i) ∧
      4 ≤ (coordinateComponent E i).ncard
  · obtain ⟨i,ci,di⟩ := ex
    have pn := (ordinary prep hr ci q (component_ne (live i)) i (mem_coordinateComponent_self E i)).1
    refine ⟨_,pn,?_⟩
    intro j cj dj r e k hk
    have same := no_pair prep hr q live i j ci cj di dj
    have z := ci i (mem_coordinateComponent_self E i) k (same.ge hk) _ (words_mem a η r)
    rw [← z,words_apply,dotProduct_comm,e]
  obtain ⟨f,fn⟩ := exists_ne (0 : V K)
  exact ⟨f,fn,fun i ci di => (ex ⟨i,ci,di⟩).elim⟩

end
end Length39
