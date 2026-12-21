module

public import Support

@[expose] public section

/-! Restrict the normalizing row variable to the three-plane given by J.
The second and third coefficient spaces keep their original dimensions. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

abbrev P3 (K : Type*) := Fin 3 → K
abbrev Chart (K : Type*) := Matrix (Fin 3) (Fin 4) K
abbrev M4 (K : Type*) := Matrix (Fin 4) (Fin 4) K

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

def word : P3 K →ₗ[K] (I → K) :=
  a.toCoefficients.alpha.comp ((vecMulVecBilin K K η).comp J.vecMulLinear)

abbrev M3 := (word a η J).range
abbrev B0 := a.toCoefficients.betaInto (coordinateHyperplane η)
abbrev D3 := conductor a.toCoefficients.gamma.range (M3 a η J)
abbrev Z3 := conductor (B0 a η) (M3 a η J)
abbrev E3 := M3 a η J * D3 a η J
abbrev physical := conductorPhysicalSpace a.toCoefficients.gamma (M3 a η J)
abbrev projected := (physical a η J).map (mulLeftLinearMap (Fin 4) K J)

theorem word_spec (u : P3 K) :
    word a η J u = a.toCoefficients.alpha (vecMulVec η (u ᵥ* J)) := rfl

theorem M_sub : M3 a η J ≤ Rank344.M a η := by
  rintro _ ⟨u,rfl⟩
  exact ⟨_,(hyperplaneInput η (u ᵥ* J)).property,rfl⟩

theorem word_injective (hη : η ≠ 0) (hJ : Function.Injective J.vecMulLinear) :
    Function.Injective (word a η J) := by
  intro u v he
  apply hJ
  apply hyperplaneInput_injective η hη
  exact Subtype.ext (a.alpha_injective he)

theorem budget (hη : η ≠ 0) (hJ : Function.Injective J.vecMulLinear)
    (h1 : (1 : I → K) ∈ M3 a η J)
    (hNZ : ∀ x ∈ Rank344.M a η, ∀ y ∈ B0 a η, x * y = 0 → x = 0 ∨ y = 0) :
    84 ≤ finrank K (D3 a η J) + finrank K (Z3 a η J) + 2 * Fintype.card I ∧
    finrank K (Z3 a η J) ≤ 10 := by
  have hF : finrank K (coordinateHyperplane η) = 3 := by
    have ht := finrank_coordinateHyperplane_add_one η hη
    rw [Fintype.card_fin] at ht
    omega
  have hc : 1 ≤ Fintype.card (Fin 4) := by decide
  obtain ⟨_,hb,hn⟩ := a.restricted_dimensions (coordinateHyperplane η) 1 hc hF
  simp only [Fintype.card_fin] at hb hn
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J hη hJ)]
    simp [P3]
  have ho : M3 a η J * B0 a η ≤ coordinateOrthogonal a.toCoefficients.gamma.range := by
    apply le_trans _ (a.restricted_product_le_orthogonal (coordinateHyperplane η))
    rw [mul_comm, mul_le_iff_le_conductor]
    exact (M_sub a η J).trans ((mul_le_iff_le_conductor _ _ _).mp (by rw [mul_comm]))
  have hb' := (le_coordinateOrthogonal_mul_iff _ _ _).mpr ho
  have h := two_conductor_dimension_sum_bound _ _ _ h1 hm hb'
  rw [hn,hb] at h
  constructor
  · change 3 * (4*4) + 4*(4-1) ≤ finrank K (D3 a η J) + finrank K (Z3 a η J) +
      2 * (Fintype.card I - 4*(4-1)) at h
    have hi := a.toCoefficients.gamma.range.finrank_le
    rw [hn, Module.finrank_fintype_fun_eq_card] at hi
    omega
  · by_cases hz : Z3 a η J = ⊥
    · rw [hz,finrank_bot]; omega
    have hg := saturated_growth_of_noZeroDivisors (M3 a η J) (B0 a η) h1 hz
      (fun _ hx _ hy => hNZ _ (M_sub a η J hx) _ hy)
    have hl := Submodule.finrank_mono (mul_conductor_le (M3 a η J) (B0 a η))
    change finrank K (B0 a η) = 12 at hb
    rw [hm] at hg
    rw [hb] at hl
    exact Nat.le_of_add_le_add_left (a := 3) (hg.trans (Nat.add_le_add_right hl 1))

def first (d : D3 a η J) : P3 K →ₗ[K] M4 K :=
  ((conductorLift a.toCoefficients.gamma a.gamma_injective (M3 a η J)).flip d).comp
    (word a η J).rangeRestrict

theorem gamma_first (d : D3 a η J) (u : P3 K) :
    a.toCoefficients.gamma (first a η J d u) = word a η J u * d.val :=
  map_conductorLift _ a.gamma_injective _ _ _

theorem beta_sub : B0 a η ≤ a.toCoefficients.beta.range := by
  rintro _ ⟨B,_,rfl⟩
  exact ⟨B,rfl⟩

def second (z : Z3 a η J) : P3 K →ₗ[K] M4 K :=
  ((conductorLift a.toCoefficients.beta a.beta_injective (M3 a η J)).flip
    ⟨z.val,conductor_mono (beta_sub a η) z.property⟩).comp (word a η J).rangeRestrict

theorem beta_second (z : Z3 a η J) (u : P3 K) :
    a.toCoefficients.beta (second a η J z u) = word a η J u * z.val :=
  map_conductorLift _ a.beta_injective _ _ _

theorem second_into (z : Z3 a η J) (u : P3 K) :
    second a η J z u ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
  obtain ⟨B,hB,he⟩ := mem_conductor.mp z.property (word a η J u) ⟨u,rfl⟩
  rwa [a.beta_injective ((beta_second a η J z u).trans he.symm)]

theorem span_first :
    physical a η J = Submodule.span K
      (Set.range (fun t : D3 a η J × P3 K => first a η J t.1 t.2)) := by
  rw [physical,conductorPhysicalSpace_eq_span _ a.gamma_injective]
  congr 1
  ext C
  constructor
  · rintro ⟨⟨⟨w,u,rfl⟩,d⟩,rfl⟩
    exact ⟨(d,u),rfl⟩
  · rintro ⟨⟨d,u⟩,rfl⟩
    exact ⟨((word a η J).rangeRestrict u,d),rfl⟩

theorem reciprocity (hη : η ≠ 0) (d : D3 a η J) (u v : P3 K) :
    (u ᵥ* J) ᵥ* first a η J d v = (v ᵥ* J) ᵥ* first a η J d u := by
  apply hyperplaneInput_injective η hη
  apply Subtype.ext
  rw [hyperplaneInput_val,hyperplaneInput_val,
    ← vecMulVec_mul η (u ᵥ* J),← vecMulVec_mul η (v ᵥ* J)]
  rw [a.rotate.rotate.exact_formula, a.rotate.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.gamma (first a η J d v) i * word a η J u i) • a.V i =
    (a.toCoefficients.gamma (first a η J d u) i * word a η J v i) • a.V i
  rw [gamma_first,gamma_first,Pi.mul_apply,Pi.mul_apply]
  congr 1
  ring

theorem compatibility (d : D3 a η J) (z : Z3 a η J) (u v : P3 K) :
    first a η J d u * second a η J z v = first a η J d v * second a η J z u := by
  rw [a.rotate.exact_formula, a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (second a η J z v) i *
    a.toCoefficients.gamma (first a η J d u) i) • a.U i =
    (a.toCoefficients.beta (second a η J z u) i *
    a.toCoefficients.gamma (first a η J d v) i) • a.U i
  simp only [beta_second,gamma_first,Pi.mul_apply]
  congr 1
  ring

theorem symmetry (hη : η ≠ 0) (C : M4 K) (hc : C ∈ physical a η J)
    (z : Z3 a η J) (u v : P3 K) :
    ((u ᵥ* J) ᵥ* C) ᵥ* second a η J z v =
      ((v ᵥ* J) ᵥ* C) ᵥ* second a η J z u := by
  rw [span_first] at hc
  induction hc using Submodule.span_induction with
  | mem X h =>
    obtain ⟨⟨d,w⟩,rfl⟩ := h
    rw [reciprocity a η J hη d u w,reciprocity a η J hη d v w]
    simp only [vecMul_vecMul, Matrix.mul_assoc]
    rw [compatibility]
  | zero => simp
  | add X Y _ _ hx hy =>
    simp only [Matrix.vecMul_add, Matrix.add_vecMul,hx,hy]
  | smul r X _ hx =>
    simp only [Matrix.vecMul_smul,Matrix.smul_vecMul,hx]

def family : Z3 a η J →ₗ[K] P3 K →ₗ[K] V K →ₗ[K] coordinateHyperplane η where
  toFun z :=
    { toFun u := (second a η J z u).vecMulLinear.codRestrict _
        (fun v => (mem_matricesInto _ _).mp (second_into a η J z u) ⟨v,rfl⟩)
      map_add' := by intros; ext v q; simp
      map_smul' := by intros; ext v q; simp }
  map_add' z w := by
    have add (u : P3 K) : second a η J (z+w) u = second a η J z u + second a η J w u := by
      apply a.beta_injective
      rw [map_add,beta_second,beta_second,beta_second]
      exact mul_add _ _ _
    ext u v q
    simp [add]
  map_smul' c z := by
    have scale (u : P3 K) : second a η J (c • z) u = c • second a η J z u := by
      apply a.beta_injective
      rw [map_smul,beta_second,beta_second]
      exact mul_smul_comm _ _ _
    ext u v q
    simp [scale]

theorem family_nz (hη : η ≠ 0) (hJ : Function.Injective J.vecMulLinear)
    (h1 : (1 : I → K) ∈ M3 a η J)
    (hnz : ∀ x ∈ Rank344.M a η, ∀ y ∈ B0 a η, x * y = 0 → x = 0 ∨ y = 0) :
    ∀ z u, family a η J z u = 0 → z = 0 ∨ u = 0 := by
  intro z u h
  have hb : second a η J z u = 0 := by
    apply rowLinearEquiv.injective
    rw [map_zero,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (DFunLike.congr_fun h v)
  have hh := beta_second a η J z u
  rw [hb,map_zero] at hh
  have hz := conductor_le_of_one_mem (B0 a η) _ h1 z.property
  have hu := M_sub a η J (show word a η J u ∈ M3 a η J from ⟨u,rfl⟩)
  rcases hnz _ hu _ hz hh.symm with e | e
  · right
    exact word_injective a η J hη hJ (e.trans (map_zero _).symm)
  · exact Or.inl (Subtype.ext e)

theorem joint (hη : η ≠ 0) :
    (projected a η J).map rowLinearEquiv.toLinearMap ≤
      jointSymmetrizer (family a η J) := by
  rintro _ ⟨_,⟨C,hc,rfl⟩,rfl⟩ z u v
  apply Subtype.ext
  change rowLinearEquiv (J*C) v ᵥ* second a η J z u =
    rowLinearEquiv (J*C) u ᵥ* second a η J z v
  rw [rowLinearEquiv_apply, Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,
    ← vecMul_vecMul,← vecMul_vecMul]
  exact symmetry a η J hη C hc z v u

end
end Projection44
