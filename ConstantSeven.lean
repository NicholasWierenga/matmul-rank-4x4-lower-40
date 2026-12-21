module

public import JumpAxis
public import JumpAnswer

@[expose] public section

/-! A lifted value space cannot be invariant. Either its output
vanishes, losing a wide label, or its single-class parts have
dimension one and hence the full input matches on every component. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last
variable {v : V K}

open High39.Growth

theorem quiet_invariant (prep : Prepared a η) (hr : Fintype.card I = 39)
    (N : Submodule K (I → K)) (base : B0 a η ≤ N) (empty : N ≤ quiet a η)
    (stable : Rank344.M a η * N = N) : False := by
  have ex : ∃ i, 2 ≤ (a.U i).rank := by
    by_contra! no
    have cap := rank_one_cost a.rotate.rotate (fun i => Nat.le_of_lt_succ (no i))
    omega
  obtain ⟨i,hi⟩ := ex
  let C := (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have vanish : N ≤ C := by
    apply invariant_le_of_pointWords _ _ C prep.h1 stable
    intro z hz pt
    by_contra zn
    have zero : gammaOut a z = 0 := by
      obtain ⟨r,ru⟩ := unit_row prep
      have h : gammaOut a (words a η r * z) = 0 := quiet_iff.mp (empty hz) r
      rwa [ru,one_mul] at h
    apply Length39.no_redundancy hr z zero i zn
    intro j hj
    exact wide_constant prep i hi j (fun m hm =>
      ((isPointWord_iff_constant_on_support _ z).mp pt).2 _ hm _ _ zn hj)
  obtain ⟨z,hz,zn⟩ := all_active prep i
  exact zn (vanish (base hz))

namespace Jump
variable [Infinite K] (A : Jump a η S n v)
include A

theorem not_stable (hr : Fintype.card I = 39) (lo : 6 ≤ n)
    (tr : Triples a η) (stable : Rank344.M a η * lifted a η S v = lifted a η S v) : False := by
  let M := Rank344.M a η
  let N := lifted a η S v
  have prep := A.window.prep
  by_cases silent : N ≤ quiet a η
  · exact quiet_invariant prep hr N base_in silent stable
  have off : conductor N M = N := by
    apply le_antisymm (conductor_le_of_one_mem _ _ prep.h1)
    exact fun x hx => mem_conductor.mpr (fun m hm => stable.le (Submodule.mul_mem_mul hm hx))
  have cost (i : I) : Class a η (coordinateComponent N i) := by
    have h := saturated_component_restriction_finrank_le M N prep.h1 i
    have same : M*N = N := stable
    rw [off,same,Nat.sub_self] at h
    exact class_of_rank prep.h1 h
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,rn,rf,_⟩ := Transfer.center_pair f f
  apply A.obstruction lo hf ((dotProduct_comm _ _).trans rf) rn
  intro B
  have matchB : Matches N (a.toCoefficients.beta B) := by
    intro i j
    obtain ⟨x,hx,hi,hj,_⟩ := tr i j j B
    exact ⟨x,base_in hx,hi,hj⟩
  have cap (i : I) : finrank K (coordinateSection K N (coordinateComponent N i)) ≤ 1 ∨
      ∀ j ∈ coordinateComponent N i, words a η r j = 0 :=
    Or.inl (A.class_cap silent lo (cost i) i (mem_coordinateComponent_self N i))
  exact matchB.contribution le_rfl cap

theorem constant_seven (hr : Fintype.card I = 39) (seven : n = 7)
    (tr : Triples a η) : finrank K (defects a η S v) = 1 := by
  by_contra varies
  have lo : 6 ≤ n := by omega
  have low := A.near lo varies
  have high := A.upper
  have eq := Submodule.eq_of_le_of_finrank_le A.pool_le (by omega)
  apply A.not_stable hr lo tr
  exact le_antisymm (by
    have h := A.prod_le
    rw [eq] at h
    exact h) (le_mul_of_one_mem _ _ A.window.prep.h1)

end Jump
end
end Length39
#print axioms Length39.Jump.near
#print axioms Length39.Jump.not_stable
#print axioms Length39.Jump.constant_seven
