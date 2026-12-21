module

public import FourRequired

@[expose] public section

/-! The crossed flattening forces some second coefficient matrix
to have rank at least two. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


def broad (V₀ : M4 K) : Prop :=
  ∀ s : V K, s ≠ 0 → ¬ ∀ y : V K, s ⬝ᵥ y = 0 → V₀ *ᵥ y = 0

theorem large_label (hr : Fintype.card I = 38) : ∃ i, broad (a.V i) := by
  by_contra! bad
  have pe (i : I) : ∃ s : V K, s ≠ 0 ∧ ∀ y : V K, s ⬝ᵥ y = 0 → a.V i *ᵥ y = 0 := by
    by_contra! h
    exact bad i (by intro s sn;exact not_forall.mpr (by
      obtain ⟨y,hy,hn⟩ := h s sn
      exact ⟨y,fun he => hn (he hy)⟩))
  choose s sn hs using pe
  have read (i : I) : ∃ x : V K, s i ⬝ᵥ x = 1 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (sn i)
    exact ⟨Pi.single j (s i j)⁻¹,by rw [dotProduct_single,mul_inv_cancel₀ hj]⟩
  choose x hx using read
  have fold (i : I) (u : V K) : a.V i *ᵥ u = (s i ⬝ᵥ u) • (a.V i *ᵥ x i) := by
    have z := hs i (u - (s i ⬝ᵥ u) • x i)
      (by rw [dotProduct_sub,dotProduct_smul,hx,smul_eq_mul,mul_one,sub_self])
    rwa [mulVec_sub,mulVec_smul,sub_eq_zero] at z
  let e (j : Fin 4) : V K := Pi.single j 1
  let g : (Fin 4 → M4 K) →ₗ[K] (I → K) :=
    LinearMap.pi fun i => ∑ j, (s i ⬝ᵥ e j) •
      ((LinearMap.proj i).comp (a.toCoefficients.alpha.comp (LinearMap.proj j)))
  have read (A : Fin 4 → M4 K) (i : I) :
      g A i = ∑ j, (s i ⬝ᵥ e j) * trace (a.U i * A j) := by
    simp [g,LinearMap.sum_apply,Coefficients.alpha,traceCoordinates]
  have gi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro A hA
    have test (y : V K) : (∑ j, vecMulVec (e j) y * A j) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => a.exact_formula (A j) (vecMulVec (e j) y)) ?_
      simp only [Coefficients.evaluate,mul_vecMulVec,trace_vecMulVec]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      have he : (∑ j, trace (a.U i * A j) * ((a.V i *ᵥ e j) ⬝ᵥ y)) =
          g A i * ((a.V i *ᵥ x i) ⬝ᵥ y) := by
        rw [read,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [fold,smul_dotProduct,smul_eq_mul]
        ring
      rw [he,hA,Pi.zero_apply,zero_mul,zero_smul]
    ext j r q
    let y : V K := Pi.single r 1
    let v : V K := fun j => (y ᵥ* A j) q
    have hv : v = ∑ j, v j • e j := by
      funext i
      simp [Finset.sum_apply,e,Pi.single_apply]
    have hz : v = 0 := by
      have he := test y
      simp_rw [vecMulVec_mul] at he
      conv_lhs => rw [hv]
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      have t := congrArg (fun X : M4 K => X i q) he
      simp only [Matrix.sum_apply,vecMulVec,Matrix.of_apply,Matrix.zero_apply] at t
      simpa only [v,mul_comm] using t
    simpa [v,y] using congrFun hz j
  have le := LinearMap.finrank_le_finrank_of_injective gi
  simp [M4,Module.finrank_pi_fintype,Module.finrank_matrix,hr] at le

end
end Square39
