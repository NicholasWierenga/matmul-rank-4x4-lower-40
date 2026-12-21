module

public import ChartSignal40
public import ThreeFull40
public import FixedLineWide40

@[expose] public section

/-! A common annihilating row would force all generic first-conductor lifts to use just that row. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart Length39.Small
variable {I : Type*} [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {Q : Test K}
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

open Length39.WideFour
variable {S : Set (V K)} {b : V K} {c : I → Kˣ}

omit [FiniteDimensional K H] [Fintype I] in
theorem only_row {R : H →ₗ[K] Rect K} (cap : finrank K (symmSpace R) ≤ 3)
    (bn : b ≠ 0) (ann : ∀ h v, b ⬝ᵥ R h v = 0) :
    ∀ C ∈ symmSpace R, ∀ u, C u ∈ Submodule.span K {b} := by
  let M := Submodule.span K {b}
  let F : (P3 K →ₗ[K] M) →ₗ[K] Rect K := M.subtype.compRight K
  have inj : Function.Injective F := by
    intro x y h
    exact LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun h v)
  have zero (x : M) (h : H) (v : P3 K) : x.val ⬝ᵥ R h v = 0 := by
    obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp x.property
    rw [← e,smul_dotProduct,ann,smul_zero]
  have le : F.range ≤ symmSpace R := by
    rintro _ ⟨x,rfl⟩ h v w
    exact (zero _ _ _).trans (zero _ _ _).symm
  have eq := Submodule.eq_of_le_of_finrank_le le (by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap,
      show finrank K M = 1 from finrank_span_singleton bn,show finrank K (P3 K) = 3 by simp [P3]]
    exact cap)
  intro C h u
  obtain ⟨x,rfl⟩ := eq.ge h
  exact (x u).property

omit [FiniteDimensional K H] in
theorem fixed_word {R : H →ₗ[K] Rect K}
    (fn : f ≠ 0) (rd : Ready (a.rescale c) η J Q f) (hr : Fintype.card I = 39)
    (hz : finrank K (atZ a η f) = 4)
    (ok : AllRows R (a.rescale c) η J) (cap : finrank K (symmSpace R) ≤ 3)
    (bn : b ≠ 0) (ann : ∀ h v, b ⬝ᵥ R h v = 0) :
    ∃ y : I → K, y ≠ 0 ∧ ∀ v, f ⬝ᵥ v = 0 → words a η v * y ∈ Fixed.code a b := by
  have big : 2 ≤ finrank K (D3 (a.rescale c) η J) := by
    have h := (projected_budget rd.core hr).1
    rw [projected_dimension _ _ _ _ _ _ rd fn,hz] at h
    omega
  obtain ⟨w,hw,wn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 2).trans big))
  let d : D3 (a.rescale c) η J := ⟨w,hw⟩
  have dn : d ≠ 0 := fun e => wn (congrArg Subtype.val e)
  have hs (u : P3 K) (x : V K) : x ᵥ* first (a.rescale c) η J d u ∈ Submodule.span K {b} :=
    only_row cap bn ann _ (ok.first_sym d x) u
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one b bn
  rw [dotProduct_comm] at hx
  let y := (coordinateScale c).symm ((coordinateScale c).symm d.val)
  have twice : coordinateScale c (coordinateScale c y) = d.val := by simp [y]
  refine ⟨y,fun e => dn (Subtype.ext ?_),?_⟩
  · rw [← twice,e,map_zero,map_zero]
    rfl
  intro v hv
  obtain ⟨u,rfl⟩ := (chart_image _ fn _ _ rd.core.hR rd.hf).ge (show v ∈ coordinateHyperplane f from hv)
  let C := first (a.rescale c) η J d u
  have eq : C = vecMulVec (C *ᵥ x) b := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro z
    rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMulVec,dotProduct_mulVec]
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hs u z)
    change k • b = z ᵥ* C at hk
    rw [← hk,smul_dotProduct,hx,smul_eq_mul,mul_one]
  refine ⟨C *ᵥ x,?_⟩
  change a.toCoefficients.gamma (vecMulVec (C *ᵥ x) b) = words a η (u ᵥ* J) * y
  rw [← eq]
  apply (coordinateScale c).injective
  have eq2 : (a.toCoefficients.rescale c).gamma C = words (a.rescale c) η (u ᵥ* J) * d.val :=
    gamma_first _ _ _ d u
  rw [Coefficients.gamma_rescale,LinearMap.comp_apply,LinearEquiv.coe_coe] at eq2
  rw [eq2,
    mul_comm (words a η _),← coordinateScale_mul,mul_comm (coordinateScale c y),
    ← rescale_product a η c,twice]
end
end Length39.Four.Relations
