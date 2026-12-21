module

public import SameValues

@[expose] public section

/-! Lift each pure defect in the fixed three-dimensional value
space by a bilinear map on the whole parameter plane. -/
namespace Moving39
open Module MMRank Matrix Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K)

omit [FiniteDimensional K X] in
theorem partial_inverse :
    ∃ L : (V K →ₗ[K] Y) →ₗ[K] X, ∀ W ∈ Q.range, Q (L W) = W := by
  obtain ⟨R,hR⟩ := Q.rangeRestrict.exists_rightInverse_of_surjective Q.range_rangeRestrict
  let L := R.comp Q.range.subtype.leftInverse
  refine ⟨L,?_⟩
  intro W hW
  let w : Q.range := ⟨W,hW⟩
  have e : L W = R w := by
    change R (Q.range.subtype.leftInverse (Q.range.subtype w)) = _
    rw [LinearMap.leftInverse_apply_of_inj Q.range.ker_subtype]
  rw [e]
  exact congrArg Subtype.val (DFunLike.congr_fun hR w)

def tensor : V K →ₗ[K] Y →ₗ[K] V K →ₗ[K] Y where
  toFun f :=
    { toFun := fun y => (dotProductBilin K K f).smulRight y
      map_add' := by intro a b;apply LinearMap.ext;intro u;exact smul_add (f ⬝ᵥ u) a b
      map_smul' := by intro c y;apply LinearMap.ext;intro u;exact smul_comm (f ⬝ᵥ u) c y }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro u
    change ((f+g) ⬝ᵥ u) • y = (f ⬝ᵥ u) • y + (g ⬝ᵥ u) • y
    rw [add_dotProduct,add_smul]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro u
    change ((c • f) ⬝ᵥ u) • y = c • (f ⬝ᵥ u) • y
    rw [smul_dotProduct,smul_eq_mul,mul_smul]

variable {Q v} {S : Set (V K)}
namespace SliceData
variable (A : SliceData Q v S)
include A

theorem contains [Infinite K] (f₀ : V K) (hf₀ : f₀ ∈ S)
    (y : Y) (hy : y ∈ values Q v f₀) (f : V K) (hf : f ∈ S) :
    tensor f y ∈ Q.range := by
  rw [A.constant _ hf₀ _ hf] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  refine ⟨(f ⬝ᵥ v) • x,?_⟩
  apply LinearMap.ext
  intro u
  change Q ((f ⬝ᵥ v) • x) u = (f ⬝ᵥ u) • Q x v
  rw [map_smul,LinearMap.smul_apply,fibre_value Q f x hx v (A.good _ hf) u,
    smul_smul,mul_div_cancel₀ _ (A.good _ hf)]

theorem tensor_lift [Infinite K] (P : Submodule K (V K)) (dp : finrank K P = 3)
    (sub : S ⊆ P) (nonempty : S.Nonempty) :
    ∃ W : Submodule K Y, finrank K W = 3 ∧ ∃ M : V K →ₗ[K] W →ₗ[K] X,
      ∀ f ∈ P, ∀ y : W, ∀ u : V K, Q (M f y) u = (f ⬝ᵥ u) • y.val := by
  obtain ⟨f₀,hf₀⟩ := nonempty
  let W := values Q v f₀
  have span : Submodule.span K S = P := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr sub)
    by_contra! small
    obtain ⟨f,hf,out⟩ := A.wide _ (by omega : finrank K (Submodule.span K S) ≤ 2)
    exact out (Submodule.subset_span hf)
  obtain ⟨L,hL⟩ := partial_inverse Q
  let M : V K →ₗ[K] W →ₗ[K] X :=
    { toFun := fun f => L.comp ((tensor f).domRestrict W)
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro y
        change L (tensor (f+g) y.val) = L (tensor f y.val) + L (tensor g y.val)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c f
        apply LinearMap.ext
        intro y
        change L (tensor (c • f) y.val) = c • L (tensor f y.val)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  refine ⟨W,A.values_dim f₀ hf₀,M,?_⟩
  intro f hf y u
  have le : P ≤ Q.range.comap (tensor.flip y.val) := by
    rw [← span]
    exact Submodule.span_le.mpr (fun g hg => A.contains _ hf₀ _ y.property _ hg)
  have he := hL _ (le hf)
  exact DFunLike.congr_fun he u

end SliceData
end
end Moving39
