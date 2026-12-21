module

public import FourPlanes

@[expose] public section

/-! Intermediate hypotheses for the incidence argument. -/
namespace Square39
open MMRank Module Projection44 Rank344 Rank38
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (M : U →ₗ[K] X →ₗ[K] S)

structure Coupled : Prop where
  ud : finrank K U = 3
  sd : finrank K S = 4
  joint : ∀ x, M.flip x ∈ jointSymmetrizer B
  inj : Function.Injective M.flip
  free : ∀ L : Submodule K S, finrank K L = 1 → ¬∀ u, L ≤ blocked B u
  good : ∃ u : U, u ≠ 0 ∧ finrank K (blocked B u) ≤ 1
  cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 2
  strict : ∀ u : U, u ≠ 0 → finrank K (M u).ker ≤ 1 → 4 < finrank K X


namespace Coupled
variable (m : Coupled B M)
include m



omit [FiniteDimensional K X] [FiniteDimensional K S] in
theorem range_pos (x : X) (hx : x ≠ 0) : 0 < finrank K (M.flip x).range := by
  by_contra! h
  have z := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  exact hx (m.inj (z.trans (map_zero _).symm))

omit [FiniteDimensional K X] in
theorem good_small (u : U) (h : goodAt B u) : finrank K (linesAt M u) ≤ 1 := by
  let L := blocked B u
  have cap : finrank K L ≤ 1 := h.2
  have ex : ∃ v : U, finrank K L = 1 → ¬ L ≤ blocked B v := by
    by_cases h0 : finrank K L = 1
    · obtain ⟨v,hv⟩ := not_forall.mp (m.free L h0)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun e => (h0 e).elim⟩
  obtain ⟨v,hv⟩ := ex
  have sub (x : linesAt M u) : (M.flip x.val).range ≤ L := range_blocked (m.joint x.val) x.property
  let g := (M v).domRestrict (linesAt M u)
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    have p := range_pos B M m x.val (fun h => hn (Subtype.ext h))
    have le := Submodule.finrank_mono (sub x)
    have eq := Submodule.eq_of_le_of_finrank_le (sub x) (by omega)
    exact hv (by omega) (eq ▸ range_blocked (m.joint x.val) hx)
  have le : g.range ≤ L := by
    rintro _ ⟨x,rfl⟩
    exact sub x ⟨v,rfl⟩
  have ht := (Submodule.finrank_mono le).trans cap
  rwa [LinearMap.finrank_range_of_inj hi] at ht

theorem five : finrank K X = 5 := by
  obtain ⟨u,hu,h⟩ := m.good
  have lo := good_small B M m u ⟨hu,h⟩
  have he := m.strict u hu lo
  have ht := (M u).finrank_range_add_finrank_ker
  have hr := (M u).range.finrank_le
  have hs := m.sd
  unfold linesAt at lo
  omega

theorem good_kernel (u : U) (hu : goodAt B u) :
    finrank K (M u).ker = 1 ∧ Function.Surjective (M u) := by
  have lo := good_small B M m u hu
  have he := five B M m
  have ht := (M u).finrank_range_add_finrank_ker
  have hr := (M u).range.finrank_le
  have hs := m.sd
  unfold linesAt at lo
  exact ⟨by omega,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))⟩

omit [FiniteDimensional K X] [FiniteDimensional K U] in
theorem sight_wide (u : U) (hu : u ≠ 0) : 2 ≤ finrank K (sight B u).range := by
  have h := (sight B u).finrank_range_add_finrank_ker
  rw [sight_kernel,m.sd] at h
  have cap := m.cap u hu
  omega

end Coupled
end
end Square39
