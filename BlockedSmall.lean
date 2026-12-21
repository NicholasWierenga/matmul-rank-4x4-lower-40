module

public import InvariantPlane

@[expose] public section

/-! If a pencil has a fixed image plane and all its nonzero
members have rank two, it cannot share a kernel plane. -/
namespace Five39
open MMRank Module
noncomputable section
variable {K U X Y : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]

theorem blocked_small (F : U →ₗ[K] X →ₗ[K] Y) (W : Submodule K Y) [FiniteDimensional K W]
    (ud : 2 ≤ finrank K U) (xd : finrank K X = 4) (wd : finrank K W = 2)
    (full : ∀ u, u ≠ 0 → (F u).range = W) (L : Submodule K X) (sub : ∀ u, L ≤ (F u).ker) :
    finrank K L ≤ 1 := by
  have inc (u : U) (x : X) : F u x ∈ W := by
    by_cases h : u = 0
    · rw [h,map_zero];exact W.zero_mem
    exact (full u h).le ⟨_,rfl⟩
  let B : U →ₗ[K] (X ⧸ L) →ₗ[K] W :=
    { toFun := fun u => L.liftQ ((F u).codRestrict W (inc u)) (by
        intro x hx
        exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp (sub u hx))))
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := L.mkQ_surjective x
        exact Subtype.ext (DFunLike.congr_fun (map_add F u v) y)
      map_smul' := by
        intro t u
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := L.mkQ_surjective x
        exact Subtype.ext (DFunLike.congr_fun (map_smul F t u) y) }
  by_contra! big
  let _ : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K U)
  obtain ⟨u,un⟩ := exists_ne (0 : U)
  have onto (v : U) (vn : v ≠ 0) : Function.Surjective (B v) := by
    intro w
    obtain ⟨x,hx⟩ := (full v vn).ge w.property
    exact ⟨L.mkQ x,Subtype.ext hx⟩
  have dim : finrank K (X ⧸ L) = finrank K W := by
    have d := LinearMap.finrank_le_finrank_of_surjective (onto _ un)
    rw [Submodule.finrank_quotient] at d ⊢
    omega
  let _ : Nontrivial (X ⧸ L) := Module.nontrivial_of_finrank_pos
    (by omega : 0 < finrank K (X ⧸ L))
  have nz (x : X ⧸ L) (v : U) (zero : B v x = 0) : x = 0 ∨ v = 0 := by
    by_cases vn : v = 0
    · exact Or.inr vn
    have h := (B v).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (onto _ vn),finrank_top] at h
    have bot := Submodule.finrank_eq_zero.mp (by omega : finrank K (B v).ker = 0)
    exact Or.inl (bot.le (LinearMap.mem_ker.mpr zero))
  have bad := finrank_right_le_one_of_nonsingular_bilinear dim B.flip nz
  omega

end
end Five39
