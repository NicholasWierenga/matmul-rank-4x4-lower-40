module

public import Graph334

@[expose] public section

/-! The surviving three-by-three rectangle of each active entry
has an isolated edge. -/
namespace Rank334.Graph
open Finset
variable {R C : Rows} {A : J → J → Prop} {a b : J}

theorem two_points {T : Finset J} {i j : J} (hi : i ∈ T) (hj : j ∈ T) (ne : j ≠ i) :
    2 ≤ T.card := by
  have h := card_le_card (insert_subset hj (singleton_subset_iff.mpr hi))
  simpa [ne] using h

theorem selected_big (g : Cubic R C) (i : J) (T : Finset J)
    (ne : T.Nonempty) (sub : T ⊆ R i \ R a)
    (more : ∀ j ∉ C b, j ≠ i → ∀ k ∈ T, k ∈ R j → ∃ l ∈ T, l ≠ k ∧ l ∈ R j)
    (cols : ∀ k ∉ R a, 2 ≤ (C k \ C b).card) : 2 ≤ T.card := by
  obtain ⟨k,hk⟩ := ne
  have d := cols k (mem_sdiff.mp (sub hk)).2
  obtain ⟨j,hj⟩ : ∃ j ∈ C k \ C b, j ≠ i := by
    by_contra! h
    have q := card_le_card (show C k \ C b ⊆ {i} from fun j hj => mem_singleton.mpr (h _ hj))
    rw [card_singleton] at q
    omega
  obtain ⟨l,hl,lk,_⟩ := more j (mem_sdiff.mp hj.1).2 hj.2 k hk
    ((g.inc _ _).mpr (mem_sdiff.mp hj.1).1)
  exact two_points hk hl lk

theorem touch {S T U : Finset J} (c : U.card = 3) (hs : S ⊆ U) (ht : T ⊆ U)
    (ds : 2 ≤ S.card) (dt : 2 ≤ T.card) : ∃ k ∈ S, k ∈ T := by
  have hi := card_le_card (union_subset hs ht)
  have lo := card_union_add_card_inter S T
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < (S ∩ T).card)
  exact ⟨k,mem_inter.mp hk⟩

theorem isolated (g : Cubic R C) (s : Step R C A a b) (t : Step C R (Function.swap A) b a) :
    ∃ i k, Isolated R C a b i k := by
  by_contra! bad
  have rows (i) (hi : i ∉ C b) : 2 ≤ (R i \ R a).card := by
    by_contra! h
    obtain ⟨k,q⟩ := leaf g s i hi (by omega)
    exact bad i k q
  have cols (k) (hk : k ∉ R a) : 2 ≤ (C k \ C b).card := by
    by_contra! h
    obtain ⟨i,h1,h2,h3,h4,h5⟩ := leaf g.flip t k hk (by omega)
    exact bad i k ⟨h2,h1,(g.inc _ _).mpr h3,h5,h4⟩
  obtain ⟨i,hi,j,hj,ji,di,dj⟩ := narrow_pair g a b
  obtain ⟨T,tn,sub,_,more⟩ := s i hi
  have big := selected_big g i T tn sub more cols
  have cut (m : J) : R m \ R a ⊆ (R a)ᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have size := three_compl (g.row a)
  obtain ⟨k,hk,hm⟩ := touch size (sub.trans (cut i)) (cut j) big (rows j hj)
  obtain ⟨l,hl,ne,lj⟩ := more j hj ji _ hk (mem_sdiff.mp hm).1
  have hsub : ({l,k} : Finset J) ⊆ R i \ R a :=
    insert_subset (sub hl) (singleton_subset_iff.mpr (sub hk))
  have hsub' : ({l,k} : Finset J) ⊆ R j \ R a :=
    insert_subset (mem_sdiff.mpr ⟨lj,(mem_sdiff.mp (sub hl)).2⟩) (singleton_subset_iff.mpr hm)
  have eq := eq_of_subset_of_card_le hsub (by simpa [ne] using di)
  have eq' := eq_of_subset_of_card_le hsub' (by simpa [ne] using dj)
  have out : ¬ (R a)ᶜ ⊆ R i \ R a := fun u => by have := card_le_card u;omega
  obtain ⟨p,hp,pi⟩ := Set.not_subset.mp out
  have pa := mem_compl.mp hp
  have npi : i ∉ C p := fun e => pi (mem_sdiff.mpr ⟨(g.inc _ _).mpr e,pa⟩)
  have npj : j ∉ C p := by
    intro e
    apply pi
    rw [← eq,eq']
    exact mem_sdiff.mpr ⟨(g.inc _ _).mpr e,pa⟩
  obtain ⟨q,qi,qp⟩ := touch (three_compl (g.col b))
    (show ({j,i} : Finset J) ⊆ (C b)ᶜ from insert_subset (mem_compl.mpr hj)
      (singleton_subset_iff.mpr (mem_compl.mpr hi)))
    (show C p \ C b ⊆ (C b)ᶜ from fun _ e => mem_compl.mpr (mem_sdiff.mp e).2)
    (by simp [ji]) (cols p pa)
  have mem := (mem_sdiff.mp qp).1
  rcases mem_insert.mp qi with rfl|e
  · exact npj mem
  exact npi ((mem_singleton.mp e) ▸ mem)

end Rank334.Graph

#print axioms Rank334.Graph.isolated
