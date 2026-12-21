module

public import NoCommonThree40

@[expose] public section

/-! A common annihilator on a freely varying chart would make its other evaluations one-dimensional. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

open Length39.Three
variable [CharZero K] {f b : V K}

def Covers (T : H →ₗ[K] End K (V K)) :=
  ∀ b : V K, b ≠ 0 → ∃ h v, b ⬝ᵥ T h v ≠ 0

omit [FiniteDimensional K H] [CharZero K] in
theorem factor_coefficient (fn : f ≠ 0) (ann : ∀ h v, f ⬝ᵥ v = 0 → b ⬝ᵥ T h v = 0) :
    ∃ p : Dual K H, ∀ h v, b ⬝ᵥ T h v = (f ⬝ᵥ v) * p h := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  refine ⟨(dotProductBilin K K b).comp (T.flip u),?_⟩
  intro h v
  have zero := ann h (v-(f ⬝ᵥ v) • u) (by
    rw [dotProduct_sub,dotProduct_smul,(dotProduct_comm f u).trans hu,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul] at zero
  exact sub_eq_zero.mp zero

theorem no_row (P : Physical T) (openT : Covers T) (free : FreeOver (coefficients T) f)
    (fn : f ≠ 0) (bn : b ≠ 0)
    (ann : ∀ h v, f ⬝ᵥ v = 0 → b ⬝ᵥ T h v = 0) : False := by
  obtain ⟨l,eq⟩ := factor_coefficient fn ann
  obtain ⟨i,y,hy⟩ := openT b bn
  have ni : l i ≠ 0 := fun h => hy (by rw [eq,h,mul_zero])
  have varies (q : V K) : ∃ w : V K, ∀ h v, f ⬝ᵥ v = 0 → w ⬝ᵥ T h v = (q ⬝ᵥ v) * l h := by
    obtain ⟨δ,zero,df⟩ := free q
    refine ⟨δ ∘ b,?_⟩
    intro h v hv
    obtain ⟨k,hk⟩ := motion h zero
    have e := congrArg δ (eq h v)
    rw [diff_dot,hk,dotProduct_add,ann k _ hv,zero_add,eq,Derivation.leibniz,diff_dot,
      show δ ∘ f = q from funext df,hv,zero_smul,zero_add,smul_eq_mul] at e
    rw [mul_add,mul_comm (l h),mul_comm (l h)] at e
    exact add_right_cancel e
  let U := coordinateHyperplane f
  let E := (T i).domRestrict U
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v z
    by_contra n
    obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ (show v.val ≠ 0 from fun e => n (Subtype.ext e))
    obtain ⟨w,hw⟩ := varies q
    have h := hw i v.val v.property
    rw [show T i v.val = 0 from z,dotProduct_zero,hq,one_mul] at h
    exact ni h.symm
  have le : E.range ≤ coordinateHyperplane b := by
    rintro _ ⟨v,rfl⟩
    exact ann i v.val v.property
  have hit := Submodule.eq_of_le_of_finrank_le le (by
    rw [LinearMap.finrank_range_of_inj inj]
    exact (Nat.add_right_cancel (hyper_dim b bn)).le.trans_eq
      (show finrank K U = 3 from Nat.add_right_cancel (hyper_dim f fn)).symm)
  obtain ⟨v,hv,vn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K U by
      unfold U;have := hyper_dim f fn;omega))
  have sub : l.ker ≤ (T.flip v).ker := by
    intro j hj
    obtain ⟨x,hx⟩ := hit.ge (show T j v ∈ coordinateHyperplane b from ann _ _ hv)
    change T i x.val = T j v at hx
    change T j v = 0
    rw [← hx]
    have xn : x.val = 0 := by
      by_contra n
      obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ n
      obtain ⟨w,hw⟩ := varies q
      have z := hw i x.val x.property
      rw [hx,hw j v hv,LinearMap.mem_ker.mp hj,mul_zero,hq,one_mul] at z
      exact ni z.symm
    rw [xn,map_zero]
  have k := (Submodule.finrank_mono sub).trans (P.low _ vn)
  have low := l.range.finrank_le.trans_eq (finrank_self K)
  have size := l.finrank_range_add_finrank_ker
  rw [P.dim] at size
  omega

end
end Length39.Four.Relations
