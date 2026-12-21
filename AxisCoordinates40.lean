module

public import AxisBinary40

@[expose] public section

/-! In a diagonal basis the three distinguished row functionals give
    coordinates both on the argument space and on the operator space. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

variable {T : H →ₗ[K] Rect K}
variable {X : P3 K →ₗ[K] Rect K}
variable {v : Fin 3 → P3 K}

theorem dual_axes (self : ∀ i, X (v i) (v i) ≠ 0)
    (cross : ∀ i j, i ≠ j → X (v i) (v j) = 0) :
    ∃ l : P3 K ≃ₗ[K] P3 K, (∀ i j, l (v i) j = if j = i then 1 else 0) ∧
      ∀ i x, X (v i) x = l x i • X (v i) (v i) := by
  let F : P3 K →ₗ[K] P3 K :=
    { toFun x := ∑ i, x i • v i
      map_add' := by intro x y; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a x; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
        RingHom.id_apply,Finset.smul_sum] }
  have test (i : Fin 3) (x : P3 K) : X (v i) (F x) = x i • X (v i) (v i) := by
    change X (v i) (∑ j, x j • v j) = _
    rw [map_sum,Finset.sum_eq_single i]
    · rw [map_smul]
    · intro j _ hj
      rw [map_smul,cross i j hj.symm,smul_zero]
    · simp
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    funext i
    have e := test i x
    rw [hx,map_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_right (self i)
  let L := LinearEquiv.ofBijective F ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  have law (i : Fin 3) (x : P3 K) : X (v i) x = L.symm x i • X (v i) (v i) := by
    rw [← test,show F (L.symm x) = x from L.apply_symm_apply x]
  refine ⟨L.symm,?_,law⟩
  intro i j
  have e := law j (v i)
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl]
    exact (smul_left_injective K (self i)) (e.symm.trans (one_smul _ _).symm)
  rw [if_neg hj]
  exact (smul_eq_zero.mp (e.symm.trans (cross j i hj))).resolve_right (self j)

omit [FiniteDimensional K H] in
theorem row_kernel (b : Fin 3 → V K) (l : P3 K →ₗ[K] P3 K) (α : H →ₗ[K] P3 K)
    (all : Spanning T) (bn : ∀ i, b i ≠ 0)
    (lv : ∀ i j, l (v i) j = if j = i then 1 else 0)
    (eq : ∀ i g x, b i ⬝ᵥ T g x = α g i * l x i) :
    finrank K (LinearMap.pi (fun i => dotProductBilin K K (b i))).ker = 1 := by
  let R : V K →ₗ[K] P3 K := LinearMap.pi fun i => dotProductBilin K K (b i)
  have hit (i : Fin 3) : Pi.single i 1 ∈ R.range := by
    obtain ⟨g,x,hx⟩ := all _ (bn i)
    rw [eq] at hx
    have nz := left_ne_zero_of_mul hx
    refine ⟨(α g i)⁻¹ • T g (v i),?_⟩
    funext j
    change b j ⬝ᵥ ((α g i)⁻¹ • T g (v i)) = _
    rw [dotProduct_smul,eq,lv,Pi.single_apply,smul_eq_mul]
    by_cases e : j = i
    · subst j
      simp [nz]
    simp [e]
  have top : R.range = ⊤ := by
    apply top_unique
    intro t _
    have e : (∑ i, t i • (Pi.single i 1 : P3 K)) = t := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hit i)
  have dim := R.finrank_range_add_finrank_ker
  rw [top,finrank_top,show finrank K (P3 K) = 3 by simp [P3],
    show finrank K (V K) = 4 by simp [V]] at dim
  change finrank K R.ker = 1
  omega

theorem Triple.coordinates [IsAlgClosed K] (A : Triple T X) (nz : Transverse X)
    (dim : finrank K H = 3) (rank : ∀ g, g ≠ 0 → 2 ≤ finrank K (T g).range) :
    ∃ (v : Fin 3 → P3 K) (h : Fin 3 → H) (b : Fin 3 → V K)
      (α : H ≃ₗ[K] P3 K) (l : P3 K →ₗ[K] P3 K),
      (∀ i j, l (v i) j = if j = i then 1 else 0) ∧
      (∀ i j, α (h i) j = if j = i then 1 else 0) ∧
      ∀ i g x, b i ⬝ᵥ T g x = α g i * l x i := by
  obtain ⟨v,self,cross⟩ := A.diagonal nz
  obtain ⟨l,lv,law⟩ := dual_axes self cross
  let b := fun i => X (v i) (v i)
  let α : H →ₗ[K] P3 K := LinearMap.pi fun i =>
    (dotProductBilin K K (b i)).comp (T.flip (v i))
  have eq (i : Fin 3) (g : H) (x : P3 K) : b i ⬝ᵥ T g x = α g i * l x i := by
    change X (v i) (v i) ⬝ᵥ T g x = (X (v i) (v i) ⬝ᵥ T g (v i)) * l x i
    rw [A.law (v i) g (v i) x,law i x,smul_dotProduct,smul_eq_mul,mul_comm]
  have one := row_kernel (v:=v) b l.toLinearMap α A.all self lv eq
  have inj : Function.Injective α := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g hg
    by_contra ng
    have sub : (T g).range ≤ (LinearMap.pi (fun i => dotProductBilin K K (b i))).ker := by
      rintro _ ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i
      change b i ⬝ᵥ T g x = 0
      rw [eq,hg,Pi.zero_apply,zero_mul]
    exact (by decide : ¬(2:ℕ) ≤ 1)
      ((rank _ ng).trans ((Submodule.finrank_mono sub).trans_eq one))
  let D := LinearEquiv.ofBijective α ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show finrank K H = finrank K (P3 K) by rw [dim];simp [P3])).mp inj⟩
  refine ⟨v,fun i => D.symm (Pi.single i 1),b,D,l.toLinearMap,lv,?_,eq⟩
  intro i j
  rw [D.apply_symm_apply,Pi.single_apply]

end
end Length39.Four.Relations
