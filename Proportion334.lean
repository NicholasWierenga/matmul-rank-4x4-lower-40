module

public import Skew334

@[expose] public section

/-! Pointwise dependence implies a single proportion if the first
map has rank at least two. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem wedge_separates (x y z : P K) (hx : x ≠ 0) (hy : y ∉ Submodule.span K {x})
    (a : x ⨯₃ z = 0) (b : y ⨯₃ z = 0) : z = 0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (wedge_mem x z hx a)
  by_cases h : c = 0
  · rw [← hc,h,zero_smul]
  exact (hy ((Submodule.mem_span_singleton.mpr (by
    obtain ⟨k,e⟩ := Submodule.mem_span_singleton.mp
      (wedge_mem z y (by rw [← hc]; exact smul_ne_zero h hx) (by rw [← cross_anticomm,b,neg_zero]))
    exact ⟨k*c,by rw [mul_smul,hc,e]⟩)))).elim

theorem wedge_proportional (A B : V →ₗ[K] P K)
    (d : 2 ≤ finrank K A.range) (dep : ∀ x, A x ⨯₃ B x = 0) :
    ∃ c : K, B = c • A := by
  have nz : A.range ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨_,⟨x,rfl⟩,nx⟩ := A.range.ne_bot_iff.mp nz
  have out : ¬ A.range ≤ Submodule.span K {A x} := by
    intro h
    have e := Submodule.finrank_mono h
    rw [finrank_span_singleton nx] at e
    omega
  obtain ⟨_,⟨y,rfl⟩,ny⟩ := Set.not_subset.mp out
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (wedge_mem _ _ nx (dep x))
  let R := B - c • A
  have perp (u : V) : A u ⨯₃ R u = 0 := by
    change A u ⨯₃ (B u - c • A u) = 0
    rw [map_sub,map_smul,dep,cross_self,smul_zero,sub_zero]
  have perp' (u : V) (hu : R u = 0) (v : V) : A u ⨯₃ R v = 0 := by
    have e := perp (u+v)
    rwa [map_add R,hu,zero_add,map_add A,map_add,LinearMap.add_apply,perp,add_zero] at e
  have rx : R x = 0 := sub_eq_zero.mpr hc.symm
  have ry := wedge_separates _ _ _ nx ny (perp' x rx y) (perp y)
  refine ⟨c,sub_eq_zero.mp ?_⟩
  apply LinearMap.ext
  intro u
  exact wedge_separates _ _ _ nx ny (perp' x rx u) (perp' y ry u)

theorem wedge_plane (L : Submodule K (P K)) (d : finrank K L = 2)
    (x y : P K) (hx : x ∈ L) (hy : y ∈ L) (n : x ⨯₃ y ≠ 0) :
    (dotProductBilin K K (x ⨯₃ y)).ker = L := by
  have xn : x ≠ 0 := by intro e; apply n; rw [e,map_zero,LinearMap.zero_apply]
  have out : y ∉ Submodule.span K {x} := by
    intro hm
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
    exact n (by rw [map_smul,cross_self,smul_zero])
  have eq : Submodule.span K {x} ⊔ Submodule.span K {y} = L := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy))
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn,d]
  have ne : dotProductBilin K K (x ⨯₃ y) ≠ 0 := by
    intro e
    obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ n
    have h : (x ⨯₃ y) ⬝ᵥ w = 0 := DFunLike.congr_fun e w
    rw [dotProduct_comm,hw] at h
    exact one_ne_zero h
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← eq]
    apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        ((dotProduct_comm (x ⨯₃ y) x).trans (dot_self_cross _ _))
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((dotProduct_comm (x ⨯₃ y) y).trans (dot_cross_self _ _))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ne
  rw [show finrank K (P K) = 3 by simp [P]] at dim
  rw [d]
  exact Nat.le_of_succ_le_succ dim.le

end
end Rank334

#print axioms Rank334.wedge_proportional
