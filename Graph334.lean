module

public import Six334

@[expose] public section

/-! A finite incidence lemma. For an active entry (a,b), delete
the three neighbors of a and of b. In each surviving row one can
select a nonempty set of active neighbors whose intersection with
every other surviving row never has size one. -/
namespace Rank334.Graph
open Finset

abbrev Rows := J → Finset J

structure Cubic (R C : Rows) : Prop where
  row : ∀ i, (R i).card = 3
  col : ∀ k, (C k).card = 3
  inc : ∀ i k, k ∈ R i ↔ i ∈ C k
  left : Function.Injective R
  right : Function.Injective C

variable {R C : Rows} {A : J → J → Prop} {a b : J}

theorem Cubic.flip (g : Cubic R C) : Cubic C R :=
  ⟨g.col,g.row,fun i k => (g.inc k i).symm,g.right,g.left⟩

def Step (R C : Rows) (A : J → J → Prop) (a b : J) :=
  ∀ i ∉ C b, ∃ T : Finset J, T.Nonempty ∧ T ⊆ R i \ R a ∧ (∀ k ∈ T, A i k) ∧
    ∀ j ∉ C b, j ≠ i → ∀ k ∈ T, k ∈ R j → ∃ l ∈ T, l ≠ k ∧ l ∈ R j

def Isolated (R C : Rows) (a b i k : J) :=
  i ∉ C b ∧ k ∉ R a ∧ k ∈ R i ∧ R i \ R a = {k} ∧ C k \ C b = {i}

theorem three_compl {T : Finset J} (h : T.card = 3) : Tᶜ.card = 3 := by
  simp [card_compl,h,J]

theorem get_pair {T : Finset J} (h : 2 ≤ T.card) : ∃ i ∈ T, ∃ j ∈ T, j ≠ i := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp
    (show 0 < (T.erase i).card by rw [Finset.card_erase_of_mem hi];omega)
  exact ⟨i,hi,j,(mem_erase.mp hj).2,(mem_erase.mp hj).1⟩

theorem get_triple {T : Finset J} (h : T.card = 3) :
    ∃ i j k : J, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T = {i,j,k} := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨k,hk,j,hj,ne⟩ := get_pair (T := T.erase i) (by rw [card_erase_of_mem hi,h])
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  refine ⟨i,j,k,ji.symm,ki.symm,ne,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))
  simp [h,ne,ji.symm,ki.symm]

theorem singleton_of_small {T : Finset J} {i : J} (h : T.card ≤ 1) (hi : i ∈ T) :
    T = {i} := by
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using h)

theorem leaf (g : Cubic R C) (s : Step R C A a b)
    (i : J) (miss : i ∉ C b) (small : (R i \ R a).card ≤ 1) :
    ∃ k, Isolated R C a b i k := by
  obtain ⟨T,⟨k,hk⟩,sub,_,more⟩ := s i miss
  obtain ⟨ki,ka⟩ := mem_sdiff.mp (sub hk)
  have row := singleton_of_small small (sub hk)
  refine ⟨k,miss,ka,ki,row,?_⟩
  apply Finset.ext
  intro j
  rw [mem_sdiff,mem_singleton,← g.inc]
  constructor
  · rintro ⟨kj,jb⟩
    by_contra ne
    obtain ⟨l,hl,lk,_⟩ := more j jb ne k hk kj
    exact lk (mem_singleton.mp (row ▸ sub hl : l ∈ ({k} : Finset J)))
  rintro rfl
  exact ⟨ki,miss⟩

theorem narrow_pair (g : Cubic R C) (a b : J) :
    ∃ i ∉ C b, ∃ j ∉ C b, j ≠ i ∧ (R i \ R a).card ≤ 2 ∧ (R j \ R a).card ≤ 2 := by
  let S : Finset J := (C b)ᶜ
  let H := S.filter (fun i => 2 < (R i \ R a).card)
  have f (i) (hi : i ∈ H) : R i = (R a)ᶜ := by
    have sub : R i \ R a ⊆ (R a)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have low := (mem_filter.mp hi).2
    have e := eq_of_subset_of_card_le sub (by rw [three_compl (g.row a)];exact low)
    have r := eq_of_subset_of_card_le (show R i \ R a ⊆ R i from sdiff_subset)
      (by rw [g.row];exact low)
    exact r.symm.trans e
  have small : H.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    exact g.left ((f i hi).trans (f j hj).symm))
  have dim : S.card = 3 := three_compl (g.col b)
  obtain ⟨i,hi,j,hj,ne⟩ := get_pair (T := S \ H) (by
    rw [card_sdiff_of_subset (show H ⊆ S from filter_subset _ _),dim];omega)
  have q (k) (hk : k ∈ S \ H) : k ∉ C b ∧ (R k \ R a).card ≤ 2 := by
    obtain ⟨inS,out⟩ := mem_sdiff.mp hk
    exact ⟨mem_compl.mp inS,not_lt.mp (fun h => out (mem_filter.mpr ⟨inS,h⟩))⟩
  exact ⟨i,(q _ hi).1,j,(q _ hj).1,ne,(q _ hi).2,(q _ hj).2⟩

end Rank334.Graph

#print axioms Rank334.Graph.narrow_pair
