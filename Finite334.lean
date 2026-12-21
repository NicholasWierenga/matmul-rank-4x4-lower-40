module

public import Planes334

@[expose] public section

/-! Every nonzero vector belongs to at most three image hyperplanes
in a regular four-by-three pencil. -/
namespace Rank334.PencilSpace
open MMRank Matrix Module Rank344
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
variable (L : PencilSpace K) (D E : Col K)
    (hd : D ∈ L.space) (dn : D ≠ 0) (he : E ∈ L.space)
    (en : E ∉ Submodule.span K {D})

def common (J : Finset K) : Submodule K (S K) := ⨅ t ∈ J, (atPoint D E t).range

omit [IsAlgClosed K] in
theorem common_iff (J : Finset K) (y : S K) : y ∈ common D E J ↔
    ∀ t ∈ J, y ∈ (atPoint D E t).range := by simp [common]

include hd dn he en

theorem common_strict (J : Finset K) (p : K) (hp : p ∉ J) (hn : common D E J ≠ ⊥) :
    ¬ common D E J ≤ (atPoint D E p).range := by
  intro h
  apply L.no_stable _ hn _ (L.at_mem D E hd he p) (at_ne D E en p) h
  intro x hx F hf
  apply (common_iff D E J _).mpr
  intro t ht
  have ne : p ≠ t := fun e => hp (e ▸ ht)
  rw [← L.at_span D E hd dn he en p t ne] at hf
  obtain ⟨_,ha,_,hb,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ((common_iff _ _ _ _).mp hx t ht))
    (Submodule.smul_mem _ _ ⟨x,rfl⟩)

theorem common_cap (J : Finset K) :
    finrank K (common D E J) ≤ 4-J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => exact (common D E ∅).finrank_le.trans_eq (by simp [S])
  | @insert p J hp ih =>
    have eq : common D E (insert p J) = (atPoint D E p).range ⊓ common D E J := by
      ext y
      simp [common_iff]
    rw [eq,Finset.card_insert_of_notMem hp]
    by_cases z : common D E J = ⊥
    · rw [z,inf_bot_eq,finrank_bot]
      omega
    have no := L.common_strict D E hd dn he en J p hp z
    have strict : (atPoint D E p).range ⊓ common D E J < common D E J :=
      lt_of_le_of_ne inf_le_right (fun h => no (inf_eq_right.mp h))
    have dim := Submodule.finrank_lt_finrank_of_lt strict
    omega

theorem avoid (y : S K) (yn : y ≠ 0) (F : Finset K) :
    ∃ t : K, t ∉ F ∧ y ∉ (atPoint D E t).range := by
  classical
  by_contra! h
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset F
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (insert p F)
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (insert q (insert p F))
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset (insert r (insert q (insert p F)))
  simp only [Finset.mem_insert,not_or] at hq hr hs
  let J : Finset K := {s,r,q,p}
  have eq : J.card = 4 := by
    unfold J
    rw [Finset.card_insert_of_notMem (by simp [hs]),Finset.card_insert_of_notMem (by simp [hr]),
      Finset.card_insert_of_notMem (by simp [hq]),Finset.card_singleton]
  have hm : y ∈ common D E J := by
    apply (common_iff D E J y).mpr
    intro t ht
    apply h
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact hs.2.2.2
    · exact hr.2.2
    · exact hq.2
    exact hp
  have dim := L.common_cap D E hd dn he en J
  rw [eq] at dim
  rw [Submodule.finrank_eq_zero.mp (by omega : finrank K (common D E J) = 0)] at hm
  exact yn hm

end
end Rank334.PencilSpace

#print axioms Rank334.PencilSpace.avoid
