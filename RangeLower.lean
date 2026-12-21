module

public import Captures

@[expose] public section

/-! The full response has rank at least two in every direction
and rank at least three in a direction capturing all values. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

theorem response_two (prep : Prepared a η) (low : 4 ≤ finrank K (fullZ a η))
    (v : V K) (vn : v ≠ 0) : 2 ≤ finrank K (response a η v).range := by
  let L := (response a η v).ker
  let T := ((block a η).flip v).domRestrict (fullZ a η)
  have inj : Function.Injective T := by
    intro z w e
    apply sub_eq_zero.mp
    have he : realize a η (z-w) v = 0 :=
      show T (z-w) = 0 by rw [map_sub,e,sub_self]
    have prod := beta_realize a η (z-w) v
    rw [he,map_zero] at prod
    have hm := conductor_le_of_one_mem (B0 a η) _ prep.h1 (z-w).property
    have h0 : words a η v ≠ 0 :=
      fun h => vn (words_injective _ _ prep.hη (h.trans (map_zero _).symm))
    exact Subtype.ext ((prep.hnz _ (words_mem a η v) _ hm prod.symm).resolve_left h0)
  have cap := image_bound (Z:=fullZ a η) prep.hη T inj
    (fun z => realize_mem a η z v) L
    (fun z _ hs => DFunLike.congr_fun (LinearMap.mem_ker.mp hs) z)
  have dim := (response a η v).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  unfold L at cap
  omega

omit [Fintype I] in
theorem not_onto_small [IsAlgClosed K] {X W : Type*}
    [AddCommGroup X] [Module K X] [FiniteDimensional K X] [Nontrivial X]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (F : X →ₗ[K] X →ₗ[K] W) (onto : ∀ x, x ≠ 0 → Function.Surjective (F x)) :
    finrank K W ≤ 1 := by
  let D : X →ₗ[K] Dual K W →ₗ[K] Dual K X :=
    { toFun := fun x => (F x).dualMap
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro φ
        apply LinearMap.ext
        intro z
        change φ (F (x+y) z) = φ (F x z) + φ (F y z)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro t x
        apply LinearMap.ext
        intro φ
        apply LinearMap.ext
        intro z
        change φ (F (t • x) z) = t • φ (F x z)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have nz (x : X) (φ : Dual K W) (e : D x φ = 0) : x = 0 ∨ φ = 0 := by
    by_cases h : x = 0
    · left;exact h
    right
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := onto x h w
    exact DFunLike.congr_fun e v
  have b := finrank_right_le_one_of_nonsingular_bilinear
    (by simp : finrank K X = finrank K (Dual K X)) D nz
  simpa using b

theorem response_three [IsAlgClosed K] (prep : Prepared a η)
    (low : 4 ≤ finrank K (fullZ a η)) (cap : Captures a η r) (rn : r ≠ 0) :
    3 ≤ finrank K (response a η r).range := by
  let W := (response a η r).range
  let F : V K →ₗ[K] V K →ₗ[K] W :=
    { toFun := fun v => (response a η v).codRestrict W (fun x => cap v ⟨x,rfl⟩)
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_add (response a η) v w) x)
      map_smul' := by
        intro t v
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_smul (response a η) t v) x) }
  by_contra! lt
  have onto (x : V K) (xn : x ≠ 0) : Function.Surjective (F x) := by
    have eq := Submodule.eq_of_le_of_finrank_le (cap x)
      ((show finrank K (response a η r).range ≤ 2 from Nat.le_of_lt_succ lt).trans
        (response_two prep low x xn))
    intro w
    obtain ⟨v,hv⟩ := eq.ge w.property
    exact ⟨v,Subtype.ext hv⟩
  exact (by decide : ¬ (2 : ℕ) ≤ 1)
    ((response_two prep low r rn).trans (not_onto_small (K:=K) (X:=V K) (W:=W) F onto))

end
end Five39
