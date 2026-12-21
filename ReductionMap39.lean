module

public import SinglePoint39

@[expose] public section

/-! Remove a point word by a linear projection commuting with
all multipliers. The lost dimension is at most one. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


variable (M N : Submodule K (I → K))
structure Reduction (M N : Submodule K (I → K)) where
  π : (I → K) →ₗ[K] (I → K)
  small : finrank K π.ker ≤ 1
  comm : ∀ m ∈ M, ∀ x : I → K, π (m*x) = m * π x
  good : ∀ m ∈ M, ∀ y ∈ (conductor N M).map π, m*y = 0 → m = 0 ∨ y = 0

theorem reduce (dm : finrank K M = 4) (one : (1 : I → K) ∈ M) (small : VeryShort M N) :
    Nonempty (Reduction M N) := by
  by_cases h : ∀ m ∈ M, ∀ y ∈ conductor N M, m*y = 0 → m = 0 ∨ y = 0
  · refine ⟨LinearMap.id,?_,fun _ _ _ => rfl,?_⟩
    · rw [LinearMap.ker_id,finrank_bot];decide
    rintro m hm _ ⟨y,hy,rfl⟩ e
    exact h m hm y hy e
  push Not at h
  obtain ⟨m,hm,p,hp,zero,mn,pn⟩ := h
  have pt := dead_point M N small hm mn hp pn one zero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp pn
  have nz : p i ≠ 0 := hi
  let L := ((p i)⁻¹ • (LinearMap.proj i : (I → K) →ₗ[K] K))
  let F := LinearMap.id - L.smulRight p
  have act (x : I → K) : F x = x - ((p i)⁻¹ * x i) • p := rfl
  have e₀ (x : I → K) : F x i = 0 := by
    rw [act,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (p i)⁻¹,mul_assoc,
      inv_mul_cancel₀ nz,mul_one,sub_self]
  have line : Submodule.span K {p} = points M N := by
    have hp' : p ∈ N := by simpa only [one_mul] using mem_conductor.mp hp _ one
    exact Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨hp',pt⟩))
      ((single_point M N dm small).trans_eq (finrank_span_singleton pn).symm)
  refine ⟨F,?_,?_,?_⟩
  · have sub : F.ker ≤ Submodule.span K {p} := by
      intro x hx
      exact Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp
        (show x - ((p i)⁻¹ * x i) • p = 0 from hx)).symm⟩
    exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton pn)
  · intro a ha x
    obtain ⟨c,hc⟩ := pt.2 a ha
    have eq : a i = c := mul_right_cancel₀ nz
      (show a i * p i = c * p i from congrFun hc i)
    rw [act,act,mul_sub,mul_smul_comm,hc,smul_smul,Pi.mul_apply,eq,mul_comm c,← mul_assoc]
  rintro a ha _ ⟨y,hy,rfl⟩ ay
  by_cases an : a = 0
  · exact Or.inl an
  right
  by_contra yn
  have hY : F y ∈ conductor N M := by
    rw [act]
    exact Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hp)
  have dead := dead_point M N small ha an hY yn one ay
  have nY : F y ∈ N := by simpa only [one_mul] using mem_conductor.mp hY _ one
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (line.ge (Submodule.subset_span ⟨nY,dead⟩))
  have z : c * p i = 0 := (congrFun eq i).trans (e₀ y)
  rw [(mul_eq_zero.mp z).resolve_right nz,zero_smul] at eq
  exact yn eq.symm

end
end Length39.Section
