module

public import ComponentPairs
public import OneException

@[expose] public section

/-! Matching pairs suffice to force the prohibited four-dimensional
answer on a row at a good center. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}


abbrev inner (a : Square K I) (η : V K) (S : Set (V K)) (v : V K) :=
  conductor (lifted a η S v) (Rank344.M a η)

abbrev sat (a : Square K I) (η : V K) (S : Set (V K)) (v : V K) :=
  Rank344.M a η * inner a η S v

theorem sat_le : sat a η S v ≤ lifted a η S v := mul_conductor_le _ _

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem near_inner (varies : finrank K (defects a η S v) ≠ 1) :
    finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 1 := by
  have sub : pool a η S ≤ inner a η S v := fun _ hx => mem_conductor.mpr
    (fun _ hm => A.prod_le (Submodule.mul_mem_mul hm hx))
  have lb := (A.near varies).trans (Submodule.finrank_mono sub)
  have ub := A.upper
  omega

theorem near_sat (varies : finrank K (defects a η S v) ≠ 1) :
    finrank K (lifted a η S v) ≤ finrank K (sat a η S v) + 1 :=
  (A.near_inner varies).trans (Nat.add_le_add_right (Submodule.finrank_mono
    (show inner a η S v ≤ sat a η S v from le_mul_of_one_mem _ _ A.window.prep.h1)) 1)

theorem push_out (hr : Fintype.card I = 38) (varies : finrank K (defects a η S v) ≠ 1)
    (all : ∀ B, ∃ b ∈ B0 a η, Matches (sat a η S v) (a.toCoefficients.beta B - b)) :
    False := by
  let E := sat a η S v
  let N := lifted a η S v
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,rn,zero,cases⟩ := one_exception A.window.prep hr (A.window.center f hf).1
    ((Submodule.finrank_mono (show E ≤ N from sat_le)).trans (A.near_inner varies))
  have parts (i : I) : finrank K (coordinateSection K E (coordinateComponent E i)) ≤ 1 ∨
      ∀ j ∈ coordinateComponent E i, words a η r j = 0 := by
    rcases cases i with h|h
    · left
      have sub : coordinateSection K E (coordinateComponent E i) ≤
          coordinateSection K N (coordinateComponent E i) := inf_le_inf_right _ sat_le
      exact (Submodule.finrank_mono sub).trans
        (A.class_cap hr h i (mem_coordinateComponent_self E i))
    exact Or.inr h
  apply A.obstruction hf zero rn
  intro B
  obtain ⟨b,hb,agree⟩ := all B
  have ans := agree.contribution (show E ≤ N from sat_le) parts
  rw [map_sub,quiet_iff.mp (base_quiet A.window.prep hb) r,sub_zero] at ans
  exact ans

theorem proper (hr : Fintype.card I = 38) (varies : finrank K (defects a η S v) ≠ 1)
    (tr : Triples a η) : sat a η S v < lifted a η S v := by
  apply lt_of_le_not_ge sat_le
  intro back
  apply A.push_out hr varies
  intro B
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [sub_zero]
  intro i j
  obtain ⟨x,hx,hi,hj,_⟩ := tr i j j B
  exact ⟨x,back (base_in hx),hi,hj⟩

theorem no_missing (hr : Fintype.card I = 38) (varies : finrank K (defects a η S v) ≠ 1)
    (tr : Triples a η) (i : I) : active (sat a η S v) i := by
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
  have hi : finrank K N ≤ finrank K E + 1 := A.near_sat varies
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  apply A.push_out hr varies
  intro B
  obtain ⟨b,hb,hi,_,_⟩ := tr i i i B
  refine ⟨b,hb,?_⟩
  intro j k
  obtain ⟨x,hx,xi,xj,xk⟩ := tr i j k B
  have inL : x-b ∈ L := ⟨base_in (Submodule.sub_mem _ hx hb),show x i - b i = 0 from
    sub_eq_zero.mpr (xi.trans hi.symm)⟩
  exact ⟨x-b,eq.ge inL,by rw [Pi.sub_apply,Pi.sub_apply,xj],by rw [Pi.sub_apply,Pi.sub_apply,xk]⟩

theorem all_small (hr : Fintype.card I = 38) (varies : finrank K (defects a η S v) ≠ 1)
    (tr : Triples a η) (i : I) :
    Class a η (coordinateComponent (sat a η S v) i) := by
  have low := Submodule.finrank_lt_finrank_of_lt (A.proper hr varies tr)
  have hi := A.near_inner varies
  exact class_of_rank A.window.prep.h1 ((saturated_component_restriction_finrank_le
    (Rank344.M a η) (lifted a η S v) A.window.prep.h1 i).trans (by
      change finrank K (sat a η S v) - finrank K (inner a η S v) + 1 ≤ 1
      omega))

end Setting
end
end High39.Last
