module

public import FreeLow40

@[expose] public section

/-! A symmetric family vanishes in every direction of the plane
blocked by a fixed row. The row kernels have dimension at most one. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

section
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
variable (Q : P3 K →ₗ[K] V K →ₗ[K] Z)
variable (L : P3 K →ₗ[K] V K)
variable (bn : b ≠ 0) (dim : finrank K (Q.flip b).ker = 2)
variable (cap : ∀ u : P3 K, u ≠ 0 → finrank K (Q u).ker ≤ 1)
variable (swap : ∀ p q : P3 K, Q p (L q) = Q q (L p))
include bn dim cap swap

omit [Fintype I] in
theorem singular (p : P3 K) (pn : p ≠ 0) (zero : L p = 0) :
    L.range ≤ Submodule.span K {b} ∧ (Q.flip b).ker ≤ L.ker := by
  by_cases ln : L = 0
  · rw [ln,LinearMap.range_zero,LinearMap.ker_zero]
    exact ⟨bot_le,le_top⟩
  have sub (u : P3 K) (hu : u ∈ L.ker) : L.range ≤ (Q u).ker := by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,swap,LinearMap.mem_ker.mp hu,map_zero]
  have dn := (Submodule.finrank_mono (sub p zero)).trans (cap p pn)
  have dp := L.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at dp
  have lt := Submodule.one_le_finrank_iff.mpr
    (show L.range ≠ ⊥ from fun e => ln (LinearMap.range_eq_bot.mp e))
  have d := Submodule.finrank_sup_add_finrank_inf_eq L.ker (Q.flip b).ker
  have top := (L.ker ⊔ (Q.flip b).ker).finrank_le
  rw [show finrank K (P3 K) = 3 by simp [P3]] at top
  obtain ⟨u,hu,un⟩ := (L.ker ⊓ (Q.flip b).ker).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  have inL := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (show b ∈ (Q u).ker from hu.2)
  have eq := Submodule.eq_of_le_of_finrank_le inL
    (by rw [finrank_span_singleton bn];exact cap _ un)
  have line := (sub u hu.1).trans eq.ge
  refine ⟨line,?_⟩
  have same := Submodule.eq_of_le_of_finrank_le line
    (by rw [finrank_span_singleton bn];exact lt)
  have le : L.ker ≤ (Q.flip b).ker := by
    intro x hx
    exact sub _ hx (same.ge (Submodule.mem_span_singleton_self _))
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).ge

end

section
variable {Z : Type*} [AddCommGroup Z] [Module K Z]
variable (Q : P3 K →ₗ[K] V K →ₗ[K] Z)
variable (F : P3 K →ₗ[K] P3 K →ₗ[K] V K)
variable (bn : b ≠ 0) (dim : finrank K (Q.flip b).ker = 2)
variable (cap : ∀ u : P3 K, u ≠ 0 → finrank K (Q u).ker ≤ 1)
variable (swap : ∀ w p q : P3 K, Q p (F w q) = Q q (F w p))
variable (sym : ∀ p q, F p q = F q p)
include bn dim cap swap sym

omit [Fintype I] in
theorem symmetric [IsAlgClosed K] (nz : F ≠ 0) (u : P3 K) (hu : Q u b = 0) :
    F u = 0 := by
  obtain ⟨x,xn,y,yn,e⟩ := singular_test F nz sym
  have non : x ≠ 0 := fun h => xn (by rw [h,map_zero])
  let H := (Q.flip b).ker
  have vanish := (singular Q (F x) bn dim cap (swap x) y yn e).2
  have narrow (v : P3 K) (hv : v ∈ H) : (F v).range ≤ Submodule.span K {b} := by
    apply (singular Q (F v) bn dim cap (swap v) x non _).1
    rw [sym]
    exact vanish hv
  apply LinearMap.ext
  intro w
  have sub : H.map (F w) ≤ Submodule.span K {b} := by
    rintro _ ⟨v,hv,rfl⟩
    rw [sym]
    exact narrow v hv ⟨w,rfl⟩
  have low := Submodule.finrank_mono sub
  rw [finrank_span_singleton bn] at low
  have eq := count_kernel (F w) H
  change finrank K H = 2 at dim
  obtain ⟨v,hv,vn⟩ := (H ⊓ (F w).ker).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  rw [sym]
  exact (singular Q (F w) bn dim cap (swap w) v vn hv.2).2 (show u ∈ H from hu)

end

end
end Length39.FiveFour

#print axioms Length39.FiveFour.symmetric

