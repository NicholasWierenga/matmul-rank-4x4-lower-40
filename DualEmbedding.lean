module

public import DualSpan

@[expose] public section

/-! Each linear reading of the full response gives a member of
the dual physical span. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem split_linear {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (L : (X →ₗ[K] V K) →ₗ[K] V K) :
    ∃ (z : Fin (finrank K X) → X) (A : Fin (finrank K X) → End K (V K)),
      ∀ T : X →ₗ[K] V K, L T = ∑ j, A j (T (z j)) := by
  let b := Module.finBasis K X
  let E : Fin (finrank K X) → V K →ₗ[K] (X →ₗ[K] V K) := fun i =>
    { toFun := fun v => (b.coord i).smulRight v
      map_add' := by intro x y;apply LinearMap.ext;intro z;exact smul_add _ x y
      map_smul' := by intro c x;apply LinearMap.ext;intro z;exact smul_comm _ c x }
  refine ⟨b,fun j => L.comp (E j),?_⟩
  intro T
  have eq : ∑ j, E j (T (b j)) = T := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change ∑ j, b.repr x j • T (b j) = T x
    simpa only [map_sum,map_smul] using congrArg T (b.sum_repr x)
  simp only [LinearMap.comp_apply,← map_sum,eq]

theorem from_column (z : fullZ a η) (A : M4 K) (v x : V K) :
    dualTest a η (z.val * a.toCoefficients.alpha A) v x =
      (response a η v x z) ᵥ* A := by
  change rowLinearEquiv (gammaOut a (words a η v * (z.val * a.toCoefficients.alpha A))) x =
    (x ᵥ* realize a η z v) ᵥ* A
  rw [← mul_assoc,← beta_realize,mul_comm,gammaOut_mul,rowLinearEquiv_apply,
    vecMulLinear_apply,vecMul_vecMul]

theorem read_all (L : FullOutput a η →ₗ[K] V K) :
    ∃ y, ∀ v x, dualTest a η y v x = L (response a η v x) := by
  obtain ⟨z,A,h⟩ := split_linear L
  let M := fun j => rowLinearEquiv.symm (A j)
  refine ⟨∑ j, (z j).val * a.toCoefficients.alpha (M j),?_⟩
  intro v x
  rw [map_sum,LinearMap.sum_apply,LinearMap.sum_apply,h]
  apply Finset.sum_congr rfl
  intro j _
  rw [from_column]
  have e : rowLinearEquiv (M j) = A j := LinearEquiv.apply_symm_apply _ _
  rw [rowLinearEquiv_apply] at e
  exact DFunLike.congr_fun e _

abbrev planeValues (a : Square K I) (η : V K) :=
  ⨆ v : V K, (response a η v).range

def normalizedRead (a : Square K I) (η : V K) :
    V K →ₗ[K] V K →ₗ[K] planeValues a η where
  toFun v := (response a η v).codRestrict _ (fun x => (le_iSup
    (fun u => (response a η u).range) v) ⟨x,rfl⟩)
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_add (response a η) v w) x)
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (map_smul (response a η) c v) x)

def probes (a : Square K I) (η : V K) :
    (planeValues a η →ₗ[K] V K) →ₗ[K] Double K where
  toFun R := (R.compRight K).comp (normalizedRead a η)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem probes_sub : (probes a η).range ≤ (dualTest a η).range := by
  rintro _ ⟨R,rfl⟩
  obtain ⟨L,hL⟩ := R.exists_extend
  obtain ⟨y,hy⟩ := read_all L
  refine ⟨y,?_⟩
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  rw [hy]
  exact DFunLike.congr_fun hL (normalizedRead a η v x)

theorem probes_inj : Function.Injective (probes a η) := by
  intro R₁ R₂ he
  apply sub_eq_zero.mp
  let R := R₁ - R₂
  have hR : probes a η R = 0 := by rw [show R = R₁ - R₂ from rfl,map_sub,he,sub_self]
  obtain ⟨L,hL⟩ := R.exists_extend
  have sub : planeValues a η ≤ L.ker := by
    apply iSup_le
    intro v
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (DFunLike.congr_fun hL (normalizedRead a η v x)).trans
      (DFunLike.congr_fun (DFunLike.congr_fun hR v) x)
  apply LinearMap.ext
  intro q
  exact (DFunLike.congr_fun hL q).symm.trans (LinearMap.mem_ker.mp (sub q.property))

end
end High39
