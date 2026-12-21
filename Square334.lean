module

public import Isolation334

@[expose] public section

/-! Any isolated edge in the remaining rectangle precludes a
four-cycle through the original edge. Otherwise two rows have
identical sets of three neighbors. -/
namespace Rank334.Graph
open Finset
variable {R C : Rows} {A : J → J → Prop} {a b : J}

theorem replace_one (g : Cubic R C) (ab : b ∈ R a)
    {i k : J} (ib : i ∉ C b) (outer : R i \ R a = {k}) :
    ∀ c ∈ R a, c ≠ b → c ∈ R i := by
  have e : R i ∩ R a = (R a).erase b := by
    apply eq_of_subset_of_card_le
    · intro c h
      obtain ⟨ci,ca⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨fun z => ib ((g.inc _ _).mp (z ▸ ci)),ca⟩
    have count := card_sdiff_add_card_inter (R i) (R a)
    rw [outer,card_singleton,g.row] at count
    rw [card_erase_of_mem ab,g.row]
    omega
  intro c hc ne
  exact (mem_inter.mp (e.ge (mem_erase.mpr ⟨ne,hc⟩))).1

theorem cycle_free (g : Cubic R C) (ab : b ∈ R a)
    {i k : J} (iso : Isolated R C a b i k)
    (r c : J) (ra : r ≠ a) (cb : c ≠ b) (rb : b ∈ R r) (ca : c ∈ R a) :
    c ∉ R r := by
  intro cr
  obtain ⟨ib,ka,ki,row,col⟩ := iso
  have ci := replace_one g ab ib row _ ca cb
  have ia : i ≠ a := fun e => ka (e ▸ ki)
  have ir : i ≠ r := fun e => ib ((g.inc _ _).mp (e.symm ▸ rb))
  have triple : C c = {i,r,a} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ((g.inc _ _).mp ci)
      (insert_subset ((g.inc _ _).mp cr) (singleton_subset_iff.mpr ((g.inc _ _).mp ca))))
    rw [g.col]
    simp [ir,ia,ra]
  have kb : k ≠ b := fun e => ka (e.symm ▸ ab)
  have kc : k ≠ c := fun e => ka (e.symm ▸ ca)
  let J' := ((C b)ᶜ).erase i
  have sz : J'.card = 2 := by
    unfold J'
    rw [card_erase_of_mem (mem_compl.mpr ib),three_compl (g.col b)]
  have twins (j) (hj : j ∈ J') : R j = ({k,c,b} : Finset J)ᶜ := by
    have jb := mem_compl.mp (mem_erase.mp hj).2
    have ji := (mem_erase.mp hj).1
    have jk : j ∉ C k := fun e => ji (mem_singleton.mp
      (col ▸ mem_sdiff.mpr ⟨e,jb⟩ : j ∈ ({i} : Finset J)))
    have jc : j ∉ C c := by
      rw [triple]
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨ji,fun e => jb (e.symm ▸ (g.inc _ _).mp rb),fun e => jb (e.symm ▸ (g.inc _ _).mp ab)⟩
    apply eq_of_subset_of_card_le
    · intro m hm
      rw [mem_compl,mem_insert,mem_insert,mem_singleton,not_or,not_or]
      exact ⟨fun e => jk ((g.inc _ _).mp (e ▸ hm)),fun e => jc ((g.inc _ _).mp (e ▸ hm)),
        fun e => jb ((g.inc _ _).mp (e ▸ hm))⟩
    rw [three_compl (by simp [kc,kb,cb]),g.row]
  obtain ⟨x,hx,y,hy,ne⟩ := get_pair sz.ge
  exact ne (g.left ((twins y hy).trans (twins x hx).symm))

end Rank334.Graph

#print axioms Rank334.Graph.cycle_free
