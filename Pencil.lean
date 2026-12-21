module

public import Stationary
public import Extra

@[expose] public section

/-! The projected first conductor as a space of symmetric bilinear forms
with values in four dimensions. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev H := (projected a η J).map rowLinearEquiv.toLinearMap

theorem dim_H : finrank K (H a η J) = finrank K (projected a η J) :=
  LinearEquiv.finrank_map_eq _ _

def pencil : D3 a η J →ₗ[K] P3 K →ₗ[K] P3 K →ₗ[K] V K where
  toFun d := rowLinearEquiv.toLinearMap.comp
    ((mulLeftLinearMap (Fin 4) K J).comp (first a η J d))
  map_add' d e := by
    apply LinearMap.ext
    intro u
    have add : first a η J (d+e) u = first a η J d u + first a η J e u := by
      apply a.gamma_injective
      rw [map_add,gamma_first,gamma_first,gamma_first]
      exact mul_add _ _ _
    simp only [LinearMap.comp_apply,LinearMap.add_apply,add,map_add]
  map_smul' c d := by
    apply LinearMap.ext
    intro u
    have scale : first a η J (c • d) u = c • first a η J d u := by
      apply a.gamma_injective
      rw [map_smul,gamma_first,gamma_first]
      exact mul_smul_comm _ _ _
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,scale,map_smul,RingHom.id_apply]

theorem pencil_sym (hη : η ≠ 0) :
    ∀ Y ∈ (pencil a η J).range, ∀ u v, Y u v = Y v u := by
  rintro _ ⟨d,rfl⟩ u v
  change rowLinearEquiv (J * first a η J d u) v = rowLinearEquiv (J * first a η J d v) u
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply]
  rw [← vecMul_vecMul,← vecMul_vecMul,reciprocity a η J hη]

theorem pencil_into :
    ∀ Y ∈ (pencil a η J).range, ∀ u, Y u ∈ H a η J := by
  rintro _ ⟨d,rfl⟩ u
  refine ⟨_,⟨first a η J d u,?_,rfl⟩,rfl⟩
  rw [span_first]
  exact Submodule.subset_span ⟨(d,u),rfl⟩

theorem pencil_bound (hη : η ≠ 0) (hηg : MatrixColumnGeneric a.U η)
    (R : Test K) (hR : J*R=1) (hg : Generic a η J)
    (h1 : (1 : I → K) ∈ M3 a η J) (hlen : Fintype.card I ≤ 36) :
    finrank K (D3 a η J) ≤ finrank K (pencil a η J).range + 2 := by
  let f := mulLeftLinearMap (Fin 4) K J
  let N := (pencil a η J).ker.map (D3 a η J).subtype
  have sur : Function.Surjective f := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
  have hk : finrank K f.ker ≤ 4 := by
    have ht := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top] at ht
    simp only [Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] at ht
    exact Nat.le_of_add_le_add_left (a := 12) ht.le
  have sub : M3 a η J * N ≤ f.ker.map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨d,hd,rfl⟩
    refine ⟨first a η J d u,?_,gamma_first a η J d u⟩
    apply LinearMap.mem_ker.mpr
    apply rowLinearEquiv.injective
    rw [map_zero]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hd) u
  have limit := (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ _).trans hk)
  have hJ := rows_inj J R hR
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J hη hJ)]
    simp [P3]
  have hdim : finrank K N ≤ 2 := by
    by_cases hN : N = ⊥
    · rw [hN,finrank_bot]; decide
    have hle : N ≤ D3 a η J := by rintro _ ⟨d,_,rfl⟩; exact d.property
    have h := coordinate_product_growth_of_noZeroDivisors (M3 a η J) N
      (Submodule.one_le_finrank_iff.mp (by omega)) hN
      (fun m hm d hd => nozero a η J hη hηg hJ hg h1 hlen m hm d (hle hd))
    omega
  unfold N at hdim
  rw [Submodule.finrank_map_subtype_eq] at hdim
  have hsum := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D3 a η J))
    (V₂ := P3 K →ₗ[K] P3 K →ₗ[K] V K) (pencil a η J)
  exact hsum.ge.trans (Nat.add_le_add_left hdim _)

theorem no_fixed_line (hη : η ≠ 0) (hJ : Function.Injective J.vecMulLinear)
    (h1 : (1 : I → K) ∈ M3 a η J)
    (hnz : ∀ x ∈ Rank344.M a η, ∀ y ∈ B0 a η, x * y = 0 → x = 0 ∨ y = 0)
    (hz : 8 ≤ finrank K (Z3 a η J))
    (L : Submodule K (V K)) (hL : finrank K L = 1) :
    ¬∀ u : P3 K, L ≤ Rank344.blocked (family a η J) u := by
  intro all
  let W := Submodule.span K (Set.range
    (fun t : Z3 a η J × P3 K => family a η J t.1 t.2))
  let _ : AddCommGroup W := Submodule.addCommGroup (R := K)
    (M := V K →ₗ[K] coordinateHyperplane η) W
  have kill (T : W) : L ≤ T.val.ker := by
    intro s hs
    have sub : W ≤ (LinearMap.applyₗ s).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨z,u⟩,rfl⟩
      exact Rank344.mem_blocked.mp (all u hs) z
    exact sub T.property
  have cap := finrank_le_annihilator_capacity (K := K) (V := V K)
    (W := ↥(coordinateHyperplane η)) (Z := ↥W)
    L ⊤ W.subtype W.subtype_injective (fun _ => le_top) kill
  have hF : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η hη
    omega
  rw [finrank_top,hF,hL] at cap
  have cap' : finrank K W ≤ 9 := by simpa [V] using cap
  have sub : M3 a η J * Z3 a η J ≤ W.map (a.betaOnLinearInto (coordinateHyperplane η)) := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ z hz'
    let t : Z3 a η J := ⟨z,hz'⟩
    refine ⟨family a η J t u,Submodule.subset_span ⟨(t,u),rfl⟩,?_⟩
    have ex : (coordinateHyperplane η).subtype.comp (family a η J t u) =
        rowLinearEquiv (second a η J t u) := by rw [rowLinearEquiv_apply]; rfl
    change a.toCoefficients.beta (rowLinearEquiv.symm
      ((coordinateHyperplane η).subtype.comp (family a η J t u))) = _
    rw [ex,LinearEquiv.symm_apply_apply]
    exact beta_second a η J t u
  have limit := (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ _).trans cap')
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J hη hJ)]
    simp [P3]
  have hZ : Z3 a η J ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have growth := saturated_growth_of_noZeroDivisors (M3 a η J) (B0 a η) h1 hZ
    (fun _ hx _ hy => hnz _ (M_sub a η J hx) _ hy)
  change finrank K (M3 a η J) + finrank K (Z3 a η J) ≤
    finrank K (M3 a η J * Z3 a η J) + 1 at growth
  omega

end
end Projection44
