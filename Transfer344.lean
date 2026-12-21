module

public import MomentRules344

@[expose] public section

/-! Twelve distinguished extra positions impose every quadratic
relation on the original positions, even when different progressions
were used to obtain the extra positions. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {X : Code K I} {S : Set I}

def Admissible (X : Code K I) (S : Set I) (p : Reader K I) :=
  ∃ r, Chart X S r ∧ ∃ t, Moments r p t

theorem transfer_minor (size : 11 ≤ S.ncard) (sep : distinguishes X S)
    (P : Fin 12 → Reader K I) (valid : ∀ j, Admissible X S (P j))
    (dist : ∀ i j, i ≠ j → different X (P i) (P j))
    {x y v w : I → K} (hx : x ∈ X) (hy : y ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (ok : ∀ j, agrees (P j) x y v w) (i : I) (hi : i ∈ S) :
    x i * y i = v i * w i := by
  obtain ⟨r,h,_⟩ := valid 0
  have live (j) : ∃ z ∈ X, P j z ≠ 0 := by
    obtain ⟨s,hs,t,ht⟩ := valid j
    exact ⟨_,term_mem hs.span 0 (by decide),ht.1⟩
  have smooth (j) : minors r (P j) := by
    obtain ⟨s,hs,m⟩ := valid j
    exact same_minors h hs sep size m
  let J := {j | P j (r 0) ≠ 0}
  have small : (Jᶜ : Set (Fin 12)).ncard ≤ 1 := by
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro m hm n hn
    by_contra ne
    exact unique_last h.span (smooth m) (smooth n) (not_not.mp hm) (not_not.mp hn)
      (live m) (dist m n ne)
  have enough : 11 ≤ Fintype.card J := by
    have count := J.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at count
    rw [Set.fintypeCard_eq_ncard]
    omega
  obtain ⟨t,ht⟩ := h.coords i hi
  exact extend_minor enough h.span (fun j : J => P j.val)
    (fun j => finite_point (smooth j.val) j.property)
    (fun a b ne => dist _ _ (fun e => ne (Subtype.ext e)))
    hx hy hv hw (fun j => ok j.val) ht

theorem many_tables [IsAlgClosed K] (dx : finrank K X = 6)
    (P : Fin 12 → Reader K I)
    (valid : ∀ j, ∃ Y s l, Table X Y Set.univ (P j) s l ∧ finrank K Y = 4)
    (dist : ∀ i j, i ≠ j → different X (P i) (P j))
    (card : Fintype.card I = 32)
    {x y v w : I → K} (hx : x ∈ X) (hy : y ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (ok : ∀ j, agrees (P j) x y v w) (i : I) :
    x i * y i = v i * w i := by
  let A : Set I := Set.univ \ {i}
  have eq : A.ncard = 31 := by
    have d := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ i)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,card] at d
    exact d
  obtain ⟨a,ha,b,hb,ab⟩ := (Set.one_lt_ncard (Set.toFinite A)).mp (by omega)
  let S := (Set.univ \ {a}) \ {b}
  have mem : b ∈ (Set.univ \ {a}) := ⟨Set.mem_univ _,ab.symm⟩
  have hi : i ∈ S := ⟨⟨Set.mem_univ _,Ne.symm ha.2⟩,Ne.symm hb.2⟩
  have large : 11 ≤ S.ncard := by
    unfold S
    rw [Set.ncard_sdiff_singleton_of_mem mem,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,
      Nat.card_eq_fintype_card,card]
    decide
  have all (j) : Admissible X S (P j) := by
    obtain ⟨Y,s,l,f,dy⟩ := valid j
    exact f.double_cut dx dy a b (Set.mem_univ _) (Set.mem_univ _) ab.symm
  obtain ⟨_,_,_,t,_⟩ := valid 0
  exact transfer_minor large (fun m _ n _ => t.separate m (Set.mem_univ m) n (Set.mem_univ n))
    P all dist hx hy hv hw ok i hi

end
end Rect33.Two

#print axioms Rect33.Two.many_tables

