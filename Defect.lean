module

public import OpenLine

@[expose] public section

/-! Rank-one components of a linear family of defects carried by
a hyperplane. -/
namespace Moving39
open Module MMRank Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y)


def fibre (f : V K) : Submodule K X where
  carrier := {x | ∀ u : V K, f ⬝ᵥ u = 0 → Q x u = 0}
  zero_mem' := fun u _ => by rw [map_zero];rfl
  add_mem' := by
    intro x y hx hy u hu
    rw [map_add,LinearMap.add_apply,hx u hu,hy u hu,add_zero]
  smul_mem' := by
    intro c x hx u hu
    rw [map_smul,LinearMap.smul_apply,hx u hu,smul_zero]

omit [FiniteDimensional K X] in
theorem defect_core (f : V K) : Q.ker ≤ fibre Q f := by
  intro x hx u _
  rw [LinearMap.mem_ker.mp hx]
  rfl

omit [FiniteDimensional K X] in
theorem fibre_value (f : V K) (x : X) (h : x ∈ fibre Q f)
    (u : V K) (n : f ⬝ᵥ u ≠ 0) (v : V K) : Q x v = ((f ⬝ᵥ v)/(f ⬝ᵥ u)) • Q x u := by
  let c := (f ⬝ᵥ v)/(f ⬝ᵥ u)
  have e : f ⬝ᵥ (v-c • u) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ n,sub_self]
  have he := h _ e
  rwa [map_sub,map_smul,sub_eq_zero] at he

omit [FiniteDimensional K X] in
theorem fibre_core (f : V K) (x : X) (h : x ∈ fibre Q f)
    (u : V K) (n : f ⬝ᵥ u ≠ 0) (zero : Q x u = 0) : x ∈ Q.ker := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro v
  rw [fibre_value Q f x h u n v,zero,smul_zero]
  rfl

theorem fibre_size (f u : V K) (n : f ⬝ᵥ u ≠ 0) :
    finrank K ((fibre Q f).map (Q.flip u)) + finrank K Q.ker = finrank K (fibre Q f) := by
  let X₀ := fibre Q f
  let T := (Q.flip u).domRestrict X₀
  have eq : T.ker.map X₀.subtype = Q.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact fibre_core Q f _ y.property u n hy
    · intro hx
      exact ⟨⟨x,defect_core Q f hx⟩,DFunLike.congr_fun (LinearMap.mem_ker.mp hx) u,rfl⟩
  have dim := T.finrank_range_add_finrank_ker
  rw [← Submodule.finrank_map_subtype_eq X₀ T.ker,eq] at dim
  rw [← LinearMap.range_domRestrict]
  exact dim

omit [FiniteDimensional K X] in
theorem separate_row (L : Submodule K (V K)) (f : V K) (out : f ∉ L) :
    ∃ u : V K, f ⬝ᵥ u ≠ 0 ∧ ∀ g ∈ L, g ⬝ᵥ u = 0 := by
  obtain ⟨φ,nz,hs⟩ := Submodule.exists_le_ker_of_notMem out
  let u := (dotProductEquiv K (Fin 4)).symm φ
  have eq (x : V K) : x ⬝ᵥ u = φ x :=
    (dotProduct_comm _ _).trans (DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply φ) x)
  exact ⟨u,by rwa [eq],fun g hg => by rw [eq];exact hs hg⟩

omit [FiniteDimensional K X] in
theorem fibre_inf (f : V K) (L : Submodule K (V K)) (out : f ∉ L)
    (H : Submodule K X) (sub : Q.ker ≤ H)
    (kill : ∀ u : V K, (∀ g ∈ L, g ⬝ᵥ u = 0) → H ≤ (Q.flip u).ker) :
    fibre Q f ⊓ H = Q.ker := by
  obtain ⟨u,n,hu⟩ := separate_row L f out
  exact le_antisymm (fun x hx => fibre_core _ _ _ hx.1 u n (kill u hu hx.2))
    (le_inf (defect_core _ _) sub)

end
end Moving39
