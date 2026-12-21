module

public import Rank37
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! Two operators with commutator of rank at most one have a common
eigenvector over an algebraically closed field, in any characteristic.
The determinant identity replaces division by integers in trace arguments. -/
namespace Rank38
open Module LinearMap
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem det_rank_one (v : X) (φ : X →ₗ[K] K) :
    LinearMap.det (LinearMap.id + (toSpanSingleton K X v).comp φ) = 1 + φ v := by
  let b := Module.finBasis K X
  let c := Basis.singleton Unit K
  let g := toSpanSingleton K X v
  have h : LinearMap.det (LinearMap.id + g.comp φ) =
      LinearMap.det (LinearMap.id + φ.comp g) := by
    rw [← det_toMatrix b,← det_toMatrix c,map_add,map_add,toMatrix_id,toMatrix_id,
      toMatrix_comp b c b,toMatrix_comp c b c,Matrix.det_one_add_mul_comm]
  have e : LinearMap.id + φ.comp g = (1 + φ v) • (LinearMap.id : K →ₗ[K] K) := by
    ext
    simp [g]
  rw [show toSpanSingleton K X v = g from rfl,h,e,det_smul,det_id,finrank_self,pow_one,mul_one]

theorem reverse_solution (A B : End K X) (ha : Function.Injective A) (hb : Function.Injective B)
    (v x : X) (φ : X →ₗ[K] K) (comm : ∀ y, A (B y) - B (A y) = φ y • v)
    (h : B (A x) = v) : φ x = 0 ∧ A (B x) = v := by
  let T := LinearMap.id + (toSpanSingleton K X x).comp φ
  have eq : A.comp B = (B.comp A).comp T := by
    ext y
    change A (B y) = B (A (y + φ y • x))
    rw [map_add,map_add,map_smul,map_smul,h,add_comm]
    exact sub_eq_iff_eq_add.mp (comm y)
  have hd := congrArg LinearMap.det eq
  have ht : LinearMap.det T = 1 + φ x := det_rank_one x φ
  have nz : LinearMap.det (B.comp A) ≠ 0 := fun hz =>
    det_eq_zero_iff_ker_ne_bot.mp hz (ker_eq_bot.mpr (hb.comp ha))
  have one : (1 : K) = 1 + φ x := by
    apply mul_left_cancel₀ nz
    rw [mul_one,← ht,← det_comp,← eq,det_comp,det_comp,mul_comm]
  have zero : φ x = 0 := add_left_cancel (one.symm.trans (add_zero _).symm)
  refine ⟨zero,?_⟩
  have t := comm x
  rw [zero,zero_smul,h] at t
  exact sub_eq_zero.mp t

abbrev shifted (A : End K X) (c : K) : End K X := A - c • 1

omit [FiniteDimensional K X] in
theorem regular_inj (A : End K X) (c : K) (hc : ¬ A.HasEigenvalue c) :
    Function.Injective (shifted A c) := by
  apply ker_eq_bot.mp
  rw [← End.eigenspace_def]
  exact not_not.mp (End.hasEigenvalue_iff.not.mp hc)

theorem regular_preimage (A : End K X) (c : K) (hc : ¬ A.HasEigenvalue c) (v : X) :
    ∃ x, shifted A c x = v :=
  (LinearMap.surjective_of_injective (regular_inj A c hc)) v

theorem resolvent_span [Infinite K] (A : End K X) (W : Submodule K X) (y : X)
    (h : ∀ c : K, ¬ A.HasEigenvalue c → ∀ x, shifted A c x = y → x ∈ W) : y ∈ W := by
  by_contra hn
  obtain ⟨φ,hφ,hw⟩ := Submodule.exists_le_ker_of_notMem hn
  let f : End K X := LinearMap.id - (toSpanSingleton K X ((φ y)⁻¹ • y)).comp φ
  obtain ⟨c,hc⟩ := (A.finite_hasEigenvalue.union (End.finite_hasEigenvalue (f.comp A))).exists_notMem
  obtain ⟨x,hx⟩ := regular_preimage A c (fun u => hc (Or.inl u)) y
  have mw := h c (fun u => hc (Or.inl u)) x hx
  have hy : f y = 0 := by
    change y - φ y • (φ y)⁻¹ • y = 0
    rw [smul_inv_smul₀ hφ,sub_self]
  have hf : f x = x := by
    change x - φ x • (φ y)⁻¹ • y = x
    rw [LinearMap.mem_ker.mp (hw mw),zero_smul,sub_zero]
  have hz : shifted (f.comp A) c x = shifted (f.comp A) c 0 := by
    rw [map_zero]
    change f (A x) - c • x = 0
    change A x - c • x = y at hx
    rw [sub_eq_iff_eq_add.mp hx,map_add,hy,map_smul,hf,zero_add,sub_self]
  have hx0 := regular_inj (f.comp A) c (fun u => hc (Or.inr u)) hz
  exact hn (by rw [← hx,hx0,map_zero]; exact W.zero_mem)

end
end Rank38
