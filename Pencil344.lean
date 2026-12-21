module

public import NoFixed344

@[expose] public section

/-! Bounds on spaces of bilinear maps on a three-space whose
evaluations have small kernel. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K X Y : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem all_onto (B : Three K →ₗ[K] X →ₗ[K] Y)
    (sur : ∀ v, v ≠ 0 → Function.Surjective (B v)) (dx : finrank K X ≤ 4) :
    finrank K Y ≤ 2 ∧ (finrank K X = 3 → finrank K Y ≤ 1) := by
  let T : Three K →ₗ[K] Module.Dual K Y →ₗ[K] Module.Dual K X := {
    toFun v := (B v).dualMap
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro x
      change f (B (v+w) x) = f (B v x) + f (B w x)
      rw [map_add,LinearMap.add_apply,map_add]
    map_smul' := by
      intro c v
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro x
      change f (B (c • v) x) = c • f (B v x)
      rw [map_smul,LinearMap.smul_apply,map_smul] }
  have nz (f : Module.Dual K Y) (v : Three K) (z : T.flip f v = 0) : f = 0 ∨ v = 0 := by
    by_cases e : v = 0
    · exact Or.inr e
    left
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := sur v e y
    exact DFunLike.congr_fun z x
  have dX : finrank K (Module.Dual K X) = finrank K X := by
    change finrank K (X →ₗ[K] K) = _
    rw [Module.finrank_linearMap,finrank_self,mul_one]
  have dY : finrank K (Module.Dual K Y) = finrank K Y := by
    change finrank K (Y →ₗ[K] K) = _
    rw [Module.finrank_linearMap,finrank_self,mul_one]
  constructor
  · by_contra! big
    have h := Rank334.nonsingular_target (K:=K) (A:=Module.Dual K Y) (T:=Module.Dual K X)
      (by rw [dY]; exact big) T.flip nz
    omega
  intro x3
  have dim : finrank K (Three K) = finrank K (Module.Dual K X) := by simp [dX,x3,Three]
  have h := finrank_right_le_one_of_nonsingular_bilinear dim T
    (fun v f z => (nz f v z).symm)
  rwa [dY] at h

theorem min_range (B : Three K →ₗ[K] X →ₗ[K] Y)
    (cap : ∀ v, v ≠ 0 → finrank K (B v).ker ≤ 1) (dx : finrank K X = 3 ∨ finrank K X = 4) :
    finrank K X ≤ finrank K Y := by
  by_contra! bad
  have dim (v : Three K) (vn : v ≠ 0) : finrank K (B v).range = finrank K Y := by
    have r := (B v).finrank_range_add_finrank_ker
    have c := cap v vn
    have h := (B v).range.finrank_le
    omega
  have sur (v) (vn : v ≠ 0) := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (dim v vn))
  obtain ⟨two,one⟩ := all_onto B sur (by omega)
  obtain ⟨v,vn⟩ := exists_ne (0 : Three K)
  have r := (B v).finrank_range_add_finrank_ker
  have c := cap v vn
  rw [dim v vn] at r
  omega

theorem restrict_cap (B : Three K →ₗ[K] V K →ₗ[K] X)
    (cap : ∀ v, v ≠ 0 → finrank K (B v).ker ≤ 1)
    (f : X →ₗ[K] Three K) (s : V K)
    (eq : ∀ u x, f (B u x) = (s ⬝ᵥ x) • u) (sn : s ≠ 0) :
    6 ≤ finrank K X := by
  let H := coordinateHyperplane s
  have dH : finrank K H = 3 := Nat.add_right_cancel (hyper_dim s sn)
  let G : Three K →ₗ[K] H →ₗ[K] f.ker := {
    toFun v := ((B v).domRestrict H).codRestrict _ (fun x => by
      rw [LinearMap.mem_ker,LinearMap.domRestrict_apply,eq,
        show s ⬝ᵥ x.val = 0 from x.property,zero_smul])
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro x
      exact Subtype.ext (DFunLike.congr_fun (map_add B v w) x.val)
    map_smul' := by
      intro c v
      apply LinearMap.ext
      intro x
      exact Subtype.ext (DFunLike.congr_fun (map_smul B c v) x.val) }
  have gc (v) (vn : v ≠ 0) : finrank K (G v).ker ≤ 1 := by
    have sub : (G v).ker.map H.subtype ≤ (B v).ker := by
      rintro _ ⟨x,hx,rfl⟩
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have h := (Submodule.finrank_mono sub).trans (cap v vn)
    rwa [Submodule.finrank_map_subtype_eq] at h
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have sur : Function.Surjective f := fun u =>
    ⟨_,(eq u x).trans (by rw [dotProduct_comm,hx,one_smul])⟩
  have r := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,show finrank K (Three K) = 3 by simp [Three]] at r
  have hi := min_range G gc (Or.inl dH)
  exact (Nat.add_le_add_left (dH.ge.trans hi) 3).trans_eq r

end
end Rect33

#print axioms Rect33.restrict_cap
