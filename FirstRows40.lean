module

public import TwoEverywhere40
public import ThreeCharts40
public import FixedRowSpace40

@[expose] public section

/-! All four rows of the first matrix give symmetrizers. Injectivity rules out one-dimensional evaluation of their span. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


open Length39.Small
variable {I : Type*} [Fintype I] {a : Square K I} {η f : V K}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}

def Balances (a : Square K I) (η : V K) (J : Chart K) (F : Rect K) :=
  ∀ d : D3 a η J, ∀ u v : P3 K, first a η J d u *ᵥ F v = first a η J d v *ᵥ F u

theorem balances (fn : f ≠ 0) (rd : Ready (a.rescale c) η J Q f)
    (P : P3 K →ₗ[K] coordinateHyperplane f) (act : ∀ u, (P u).val = u ᵥ* J)
    (G : coordinateHyperplane f →ₗ[K] V K) (h : G ∈ projectedMaps a η f) :
    Balances (a.rescale c) η J (G.comp P) := by
  induction h using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨z,hz,y,rfl⟩ := hx
    let Z : atZ a η f := ⟨z,hz⟩
    have eq : ((High39.Last.column a η z y).comp (coordinateHyperplane f).subtype).comp P =
        Square39.column (a.rescale c) η J (changeWords a η f c J Q fn rd Z) y := by
      apply LinearMap.ext
      intro u
      change block a η z (P u).val *ᵥ y =
        second (a.rescale c) η J (changeWords a η f c J Q fn rd Z) u *ᵥ y
      rw [act,block_chart]
    rw [eq]
    intro d u v
    change first (a.rescale c) η J d u *ᵥ
      (second (a.rescale c) η J (changeWords a η f c J Q fn rd Z) v *ᵥ y) = first (a.rescale c) η J d v *ᵥ
      (second (a.rescale c) η J (changeWords a η f c J Q fn rd Z) u *ᵥ y)
    rw [mulVec_mulVec,mulVec_mulVec,Projection44.compatibility]
  | zero =>
    intro d u v
    change _ *ᵥ (0 : V K) = _ *ᵥ (0 : V K)
    rw [mulVec_zero,mulVec_zero]
  | add x y _ _ ix iy =>
    intro d u v
    change first _ _ _ d u *ᵥ (x.comp P v + y.comp P v) = first _ _ _ d v *ᵥ (x.comp P u + y.comp P u)
    rw [mulVec_add,mulVec_add,ix d u v,iy d u v]
  | smul t x _ ix =>
    intro d u v
    change first _ _ _ d u *ᵥ (t • x.comp P v) = first _ _ _ d v *ᵥ (t • x.comp P u)
    rw [mulVec_smul,mulVec_smul,ix d u v]

def AllRows (T : H →ₗ[K] P3 K →ₗ[K] V K) (a : Square K I) (η : V K) (J : Chart K) :=
  ∀ h, Balances a η J (T h)

omit [FiniteDimensional K H] in
theorem AllRows.first_sym (ok : AllRows T a η J) (d : D3 a η J) (x : V K) :
    (Matrix.vecMulBilin K K x).comp (first a η J d) ∈ symmSpace T := by
  intro h u v
  change (x ᵥ* first a η J d u) ⬝ᵥ T h v = (x ᵥ* first a η J d v) ⬝ᵥ T h u
  rw [← dotProduct_mulVec,← dotProduct_mulVec,ok h d u v]

omit [FiniteDimensional K H] in
theorem AllRows.projected_sym (ok : AllRows T a η J) (hn : η ≠ 0) (C : Chart K) (mem : C ∈ projected a η J) :
    rowLinearEquiv C ∈ symmSpace T := by
  obtain ⟨X,hX,rfl⟩ := mem
  rw [span_first] at hX
  induction hX using Submodule.span_induction with
  | mem A hx =>
    obtain ⟨⟨d,u⟩,rfl⟩ := hx
    have eq : rowLinearEquiv (J * first a η J d u) =
        (Matrix.vecMulBilin K K (u ᵥ* J)).comp (first a η J d) := by
      apply LinearMap.ext
      intro v
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]
      change v ᵥ* (J * first a η J d u) = (u ᵥ* J) ᵥ* first a η J d v
      rw [← vecMul_vecMul,reciprocity _ _ _ hn]
    change rowLinearEquiv (J * first a η J d u) ∈ symmSpace T
    rw [eq]
    exact ok.first_sym _ _
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ hx hy
  | smul t X _ hx =>
    rw [map_smul,map_smul]
    exact Submodule.smul_mem _ _ hx

omit [FiniteDimensional K H] in
theorem AllRows.wide [Infinite K] (ok : AllRows T a η J) (rect : RectBound K 3 33)
    (rd : Ready a η J Q f) (hr : Fintype.card I = 39) (big : 5 ≤ finrank K (D3 a η J))
    (u : P3 K) (un : u ≠ 0) : 2 ≤ finrank K (R T u) := by
  let M := (LinearMap.mulLeft K (word a η J u)).domRestrict (D3 a η J)
  let B := a.toCoefficients.gamma.leftInverse.comp M
  let C := rowLinearEquiv.toLinearMap.comp B
  have nz := projected_nozero a η J rect rd.nonzero rd.core.hη rd.core.hgen
    (rows_inj _ _ rd.core.hR) rd.core.hg rd.core.h1 hr.le
  have wn : word a η J u ≠ 0 := fun e =>
    un (word_injective _ _ _ rd.core.hη (rows_inj _ _ rd.core.hR) (e.trans (map_zero _).symm))
  have eq (d : D3 a η J) : B d = first a η J d u := by
    change a.toCoefficients.gamma.leftInverse (word a η J u * d.val) = _
    rw [← gamma_first,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.gamma_injective)]
  have inside (d : D3 a η J) (x : V K) : C d x ∈ R T u := by
    change rowLinearEquiv (B d) x ∈ _
    rw [eq,rowLinearEquiv_apply,Matrix.vecMulLinear_apply]
    exact ⟨_,ok.first_sym d x,rfl⟩
  let E : D3 a η J →ₗ[K] V K →ₗ[K] R T u :=
    { toFun d := (C d).codRestrict _ (inside d)
      map_add' := by
        intro d e
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_add C d e) x)
      map_smul' := by
        intro b d
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_smul C b d) x) }
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d h
    have e : rowLinearEquiv (B d) = 0 :=
      LinearMap.ext fun x => congrArg Subtype.val (DFunLike.congr_fun h x)
    have z := rowLinearEquiv.injective (e.trans rowLinearEquiv.map_zero.symm)
    rw [eq] at z
    have hz := gamma_first a η J d u
    rw [z,map_zero] at hz
    exact Subtype.ext ((nz _ ⟨u,rfl⟩ _ d.property hz.symm).resolve_left wn)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_linearMap,show finrank K (V K) = 4 by simp [V]] at dim
  exact (show ∀ n m : ℕ, 5 ≤ n → n ≤ 4*m → 2 ≤ m by omega) _ _ big dim

end
end Length39.Four.Chart
