module

public import InverseSize40
public import Differentials40

@[expose] public section

/-! A generic center admits arbitrary first derivatives while preserving a fixed linear system of operators. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

open Length39.Three

def coefficients (T : H →ₗ[K] End K (V K)) : Set K :=
  Set.range (fun p : Fin (finrank K H) × Fin 4 × Fin 4 =>
    (LinearMap.toMatrix' (T (Module.finBasis K H p.1))) p.2.1 p.2.2)

theorem finite_coefficients (T : H →ₗ[K] End K (V K)) : (coefficients T).Finite :=
  Set.finite_range _

variable [CharZero K] {δ : Derivation ℚ K K}

omit [FiniteDimensional K H] in
theorem diff_dot (δ : Derivation ℚ K K) (x y : V K) :
    δ (x ⬝ᵥ y) = (δ ∘ x) ⬝ᵥ y + x ⬝ᵥ (δ ∘ y) := by
  simp [dotProduct,Derivation.leibniz,Finset.sum_add_distrib,mul_comm,add_comm]

theorem motion (h : H) (zero : ∀ c ∈ coefficients T, δ c = 0) :
    ∃ k : H, ∀ x : V K, δ ∘ T h x = T k x + T h (δ ∘ x) := by
  let b := Module.finBasis K H
  have base (j : Fin (finrank K H)) (x : V K) (i : Fin 4) :
      δ (T (b j) x i) = T (b j) (δ ∘ x) i := by
    let M := LinearMap.toMatrix' (T (b j))
    have hm (p q : Fin 4) : δ (M p q) = 0 := zero _ ⟨(j,p,q),rfl⟩
    have e (u : V K) : T (b j) u = M *ᵥ u := (LinearMap.toMatrix'_mulVec (T (b j)) u).symm
    rw [e,e]
    simp [Matrix.mulVec,dotProduct,Derivation.leibniz,hm]
  let c := fun j => b.repr h j
  have proj (u : V K) (i : Fin 4) : T h u i = ∑ j, c j * T (b j) u i := by
    have eq : (∑ j, c j • b j) = h := b.sum_repr h
    conv_lhs => rw [← eq]
    simp only [map_sum,LinearMap.sum_apply,Finset.sum_apply,map_smul,LinearMap.smul_apply,
      Pi.smul_apply,smul_eq_mul]
  refine ⟨∑ j, δ (c j) • b j,?_⟩
  intro x
  funext i
  rw [Function.comp_apply,proj,Pi.add_apply,proj (δ ∘ x)]
  simp only [map_sum,LinearMap.sum_apply,Finset.sum_apply,map_smul,LinearMap.smul_apply,
    Pi.smul_apply,smul_eq_mul,Derivation.leibniz,base,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

abbrev flat (T : H →ₗ[K] End K (V K)) (i : H) : Submodule K H :=
  ⨅ v : (T i).ker, (T i).range.comap (T.flip v.val)

omit [FiniteDimensional K H] [CharZero K] in
theorem in_flat {h i : H} : h ∈ flat T i ↔ ∀ v : (T i).ker, T h v.val ∈ (T i).range :=
  Submodule.mem_iInf _

theorem moving_flat (i : H) (zero : ∀ c ∈ coefficients T, δ c = 0) :
    ∃ h ∈ flat T i, ∀ v : (T i).ker, T h v.val + T i (δ ∘ v.val) = 0 := by
  obtain ⟨h,hh⟩ := motion i zero
  have eq (v : (T i).ker) : T h v.val + T i (δ ∘ v.val) = 0 := by
    rw [← hh,LinearMap.mem_ker.mp v.property]
    funext j
    exact map_zero δ
  refine ⟨h,in_flat.mpr ?_,eq⟩
  intro v
  exact ⟨-(δ ∘ v.val),by rw [map_neg,eq_neg_of_add_eq_zero_left (eq v)]⟩

end
end Length39.Four.Relations
