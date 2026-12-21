module

public import Varying39

@[expose] public section

/-! In the remaining case every component is live and has
dimension one. The saturated space is a hyperplane in the
lifted space which does not contain the base. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


namespace Varying
variable [Infinite K] (A : Varying a η S v)
include A

theorem push_out
    (all : ∀ B, ∃ b ∈ B0 a η, Matches (sat a η S v) (a.toCoefficients.beta B - b)) :
    False := by
  let E := sat a η S v
  let N := lifted a η S v
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,rn,zero,cases⟩ := exception A.window.prep A.size (A.window.center f hf).1
    ((Submodule.finrank_mono (show E ≤ N from sat_le)).trans (A.near_inner))
  have parts (i : I) : finrank K (coordinateSection K E (coordinateComponent E i)) ≤ 1 ∨
      ∀ j ∈ coordinateComponent E i, words a η r j = 0 := by
    rcases cases i with h|h
    · left
      have sub : coordinateSection K E (coordinateComponent E i) ≤
          coordinateSection K N (coordinateComponent E i) := inf_le_inf_right _ sat_le
      exact (Submodule.finrank_mono sub).trans
        (A.toJump.class_cap A.speaks le_rfl h i (mem_coordinateComponent_self E i))
    exact Or.inr h
  apply A.toJump.obstruction le_rfl hf zero rn
  intro B
  obtain ⟨b,hb,agree⟩ := all B
  have ans := agree.contribution (show E ≤ N from sat_le) parts
  rw [map_sub,quiet_iff.mp (base_quiet A.window.prep hb) r,sub_zero] at ans
  exact ans

theorem not_base : ¬ B0 a η ≤ sat a η S v := by
  intro back
  apply A.push_out
  intro B
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [sub_zero]
  intro i j
  obtain ⟨x,hx,hi,hj,_⟩ := A.triples i j j B
  exact ⟨x,back hx,hi,hj⟩

theorem no_missing
    (i : I) : active (sat a η S v) i := by
  by_contra missing
  let E := sat a η S v
  let N := lifted a η S v
  let L := N ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have le : E ≤ L := by
    intro x hx
    exact ⟨sat_le hx,show x i = 0 from by_contra (fun ne => missing ⟨x,hx,ne⟩)⟩
  obtain ⟨y,hy,yn⟩ := all_active A.window.prep i
  have lt : L < N := lt_of_le_not_ge inf_le_left (fun back => yn (back (base_in hy)).2)
  have low := Submodule.finrank_lt_finrank_of_lt lt
  have hi : finrank K N ≤ finrank K E + 1 := A.near_sat
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  apply A.push_out
  intro B
  obtain ⟨b,hb,hi,_,_⟩ := A.triples i i i B
  refine ⟨b,hb,?_⟩
  intro j k
  obtain ⟨x,hx,xi,xj,xk⟩ := A.triples i j k B
  have inL : x-b ∈ L := ⟨base_in (Submodule.sub_mem _ hx hb),show x i - b i = 0 from
    sub_eq_zero.mpr (xi.trans hi.symm)⟩
  exact ⟨x-b,eq.ge inL,by rw [Pi.sub_apply,Pi.sub_apply,xj],by rw [Pi.sub_apply,Pi.sub_apply,xk]⟩

theorem proper : sat a η S v < lifted a η S v :=
  lt_of_le_not_ge sat_le (fun h => A.not_base (base_in.trans h))

theorem full : sat a η S v ⊔ B0 a η = lifted a η S v := by
  have strict : sat a η S v < sat a η S v ⊔ B0 a η :=
    lt_of_le_not_ge le_sup_left (fun h => A.not_base (le_sup_right.trans h))
  exact Submodule.eq_of_le_of_finrank_le (sup_le sat_le base_in)
    (A.near_sat.trans (Submodule.finrank_lt_finrank_of_lt strict))

theorem one (i : I) :
    finrank K (coordinateSection K (sat a η S v) (coordinateComponent (sat a η S v) i)) ≤ 1 := by
  have same := A.constant_parts A.proper i
  have le : coordinateSection K (sat a η S v) (coordinateComponent (sat a η S v) i) ≤
      coordinateSection K (lifted a η S v) (coordinateComponent (sat a η S v) i) :=
    inf_le_inf_right _ sat_le
  exact (Submodule.finrank_mono le).trans (A.toJump.class_cap A.speaks le_rfl same i
    (mem_coordinateComponent_self _ i))

end Varying
end
end Length39
