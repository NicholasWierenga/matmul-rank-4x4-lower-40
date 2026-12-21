module

public import Signal40

@[expose] public section

/-! Elementary restrictions on a singular family of symmetric pencils. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart
variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable {G : Submodule K (Rect K)}
variable {B : D →ₗ[K] P3 K →ₗ[K] Rect K}
variable {d e : D} {r s : P3 K}

namespace Signal
variable (A : Signal G B)
include A

omit [FiniteDimensional K D] in
theorem grows (nz : B e r ≠ 0) (dead : B e r r = 0) : 2 ≤ finrank K (B e).range := by
  by_contra! tiny
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show B e r ∈ (B e).range from ⟨_,rfl⟩))
    ((Nat.le_of_lt_succ tiny).trans_eq (finrank_span_singleton nz).symm)
  apply nz
  apply LinearMap.ext
  intro x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show B e x ∈ (B e).range from ⟨_,rfl⟩))
  rw [A.sym,← hc,LinearMap.smul_apply,dead,smul_zero,LinearMap.zero_apply]

omit [FiniteDimensional K D] in
theorem kills (h : B d r = 0) (c : Rect K) (mem : c ∈ (B d).range) : c r = 0 := by
  obtain ⟨x,rfl⟩ := mem
  rw [A.sym,h,LinearMap.zero_apply]

variable [Infinite K]

omit [FiniteDimensional K D] A in
theorem reach (best : ∀ t, finrank K (B t).range ≤ finrank K (B d).range)
    (h : B d r = 0) (e : D) : B e r ∈ (B d).range := by
  apply tangent (B d) (B e) _ _ h
  intro t
  have cost := best (e - t • d)
  rw [map_sub,map_smul] at cost
  exact cost

omit [FiniteDimensional K D] in
theorem joint (small : ∀ t, finrank K (B t).range ≤ 2) :
    ∃ d e r s, r ≠ 0 ∧ s ≠ 0 ∧ B d r = 0 ∧ B e s = 0 ∧ B e r ≠ 0 ∧ B d s ≠ 0 ∧
      B e r ∈ (B d).range ∧ B d s ∈ (B e).range ∧
      2 ≤ finrank K (B d).range ∧ 2 ≤ finrank K (B e).range := by
  classical
  have ex : ∃ j, ∃ t : D, finrank K (B t).ker = j := ⟨_,0,rfl⟩
  obtain ⟨d,hd⟩ := Nat.find_spec ex
  have best (t : D) : finrank K (B t).range ≤ finrank K (B d).range := by
    have le := hd.le.trans (Nat.find_min' ex ⟨t,rfl⟩)
    have := (B d).finrank_range_add_finrank_ker
    have := (B t).finrank_range_add_finrank_ker
    omega
  have kernel (x : D) : ∃ u : P3 K, B x u = 0 ∧ u ≠ 0 := by
    have h := (B x).finrank_range_add_finrank_ker
    rw [show finrank K (P3 K) = 3 by simp [P3]] at h
    exact (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
      ((show ∀ i j : ℕ, i+j=3 → i≤2 → 1≤j by omega) _ _ h (small _)))
  obtain ⟨r,hr,rn⟩ := kernel d
  obtain ⟨e,ne⟩ := not_forall.mp (A.no_common _ rn)
  have inD := reach best hr e
  have hi := A.grows ne (A.kills hr _ inD)
  obtain ⟨s,hs,sn⟩ := kernel e
  have ns : B d s ≠ 0 := by
    intro z
    have dim := (B d).finrank_range_add_finrank_ker
    rw [show finrank K (P3 K) = 3 by simp [P3]] at dim
    have low : finrank K (B d).ker ≤ 1 := by have := best e;omega
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show s ∈ (B d).ker from z))
      (low.trans_eq (finrank_span_singleton sn).symm)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show r ∈ (B d).ker from hr))
    exact ne (by rw [← hc,map_smul,hs,smul_zero])
  have inE := reach (fun x => (small x).trans hi) hs d
  exact ⟨d,e,r,s,rn,sn,hr,hs,ne,ns,inD,inE,hi.trans (best e),hi⟩

end Signal

end
end Length39.Four.Relations
