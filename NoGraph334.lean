module

public import Square334

@[expose] public section

/-! The two-sided selection rules exclude every active edge. -/
namespace Rank334.Graph
open Finset
variable {R C : Rows} {A : J → J → Prop}

theorem no_active (g : Cubic R C) (edge : ∀ i k, A i k → k ∈ R i)
    (row : ∀ i k, A i k → Step R C A i k)
    (col : ∀ i k, A i k → Step C R (Function.swap A) k i)
    (a b : J) (act : A a b) : False := by
  have ab := edge a b act
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < ((R a).erase b).card by
    rw [card_erase_of_mem ab,g.row];decide)
  obtain ⟨cb,ca⟩ := mem_erase.mp hc
  have all (i : J) (ib : i ∉ C b) : i ∈ C c := by
    obtain ⟨T,⟨k,hk⟩,sub,active,more⟩ := row a b act i ib
    obtain ⟨ki,ka⟩ := mem_sdiff.mp (sub hk)
    obtain ⟨r,s,iso⟩ := isolated g (row i k (active _ hk)) (col i k (active _ hk))
    have one : C k \ C b ⊆ {i} := by
      intro j hj
      obtain ⟨jk,jb⟩ := mem_sdiff.mp hj
      rw [mem_singleton]
      by_contra ji
      obtain ⟨l,hl,lk,lj⟩ := more j jb ji k hk ((g.inc _ _).mpr jk)
      exact cycle_free g ki iso j l ji lk ((g.inc _ _).mpr jk) (mem_sdiff.mp (sub hl)).1 lj
    have small : (C k \ C b).card ≤ 1 := (card_le_card one).trans_eq (card_singleton _)
    obtain ⟨i',_,_,i'k,col',row'⟩ := leaf g.flip (col a b act) k ka small
    have e : i = i' := mem_singleton.mp
      (col' ▸ mem_sdiff.mpr ⟨(g.inc _ _).mp ki,ib⟩ : i ∈ ({i'} : Finset J))
    subst i'
    exact (g.inc _ _).mp (replace_one g ab ib row' c ca cb)
  have sub : (C b)ᶜ ⊆ C c := fun i hi => all i (mem_compl.mp hi)
  have eq := eq_of_subset_of_card_le sub (by rw [three_compl (g.col b),g.col])
  have bad : a ∈ (C b)ᶜ := eq.ge ((g.inc _ _).mp ca)
  exact mem_compl.mp bad ((g.inc _ _).mp ab)

end Rank334.Graph

#print axioms Rank334.Graph.no_active
