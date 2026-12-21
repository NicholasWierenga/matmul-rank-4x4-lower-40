module

public import SignalIso40

@[expose] public section

/-! A second independent symmetric family gives a simple member of the three-dimensional symmetrizer space. -/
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
variable [CharZero K] [IsAlgClosed K] (A : Signal G B)
include A

omit [FiniteDimensional K D] [CharZero K] [IsAlgClosed K] in
theorem other (inj : Function.Injective (B d)) :
    ∃ N : End K (P3 K), (∀ x y, B d (N x) y = B d x (N y)) ∧
      ∀ t : K, N ≠ t • LinearMap.id := by
  have dn : d ≠ 0 := by
    intro h
    obtain ⟨x,xn⟩ := exists_ne (0 : P3 K)
    exact xn (inj (by rw [h,map_zero];rfl))
  obtain ⟨e,_,out⟩ := IsConcreteLE.exists_of_lt
    (lt_top_iff_ne_top.mpr (show Submodule.span K {d} ≠ ⊤ from by
      intro h
      have s := Submodule.finrank_mono h.ge
      rw [finrank_top,finrank_span_singleton dn] at s
      exact (by decide : ¬(2:ℕ) ≤ 1) (A.two.trans s)))
  let N := (B d).leftInverse.comp (B e)
  have law (x : P3 K) : B d (N x) = B e x := by
    obtain ⟨u,h⟩ := (A.full inj).ge (A.inside e ⟨x,rfl⟩)
    unfold N
    rw [LinearMap.comp_apply,← h,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  refine ⟨N,fun x y => ?_,?_⟩
  · rw [law,A.sym d x,law,A.sym e]
  intro t h
  apply out
  refine Submodule.mem_span_singleton.mpr ⟨t,A.faithful ?_⟩
  apply LinearMap.ext
  intro x
  rw [map_smul,LinearMap.smul_apply,← law,h,LinearMap.smul_apply,LinearMap.id_apply,map_smul]

theorem rank_one : ∃ C ∈ G, C ≠ 0 ∧ finrank K C.range = 1 := by
  obtain ⟨d,inj⟩ := A.invertible
  obtain ⟨N,hN,bad⟩ := A.other inj
  obtain ⟨t,ht⟩ := N.exists_eigenvalue
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  let M := N - t • (LinearMap.id : End K (P3 K))
  have self (a b : P3 K) : B d (M a) b = B d a (M b) := by
    unfold M
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      map_sub,map_smul,hN]
  have dim := M.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at dim
  have result (u : P3 K) (un : u ≠ 0) (low : finrank K (B d u).range ≤ 1) :
      ∃ C ∈ G, C ≠ 0 ∧ finrank K C.range = 1 := by
    have nz : B d u ≠ 0 := fun h => un (inj (h.trans (map_zero _).symm))
    exact ⟨_,A.inside d ⟨u,rfl⟩,nz,le_antisymm low
      (Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp nz))⟩
  by_cases thin : finrank K M.range ≤ 1
  · obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp (show M ≠ 0 from fun h => bad _ (sub_eq_zero.mp h))
    apply result (M v) hv
    have eq : B d (M v) = (B d v).comp M := LinearMap.ext (self v)
    rw [eq,LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans thin
  have mx : M x = 0 := sub_eq_zero.mpr hx.apply_eq_smul
  apply result x hx.2
  have sub : M.range ≤ (B d x).ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← self,mx,map_zero,LinearMap.zero_apply]
  have le := Submodule.finrank_mono sub
  have eq := (B d x).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at eq
  omega

end Signal

end
end Length39.Four.Relations
