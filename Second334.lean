module

public import Column334

@[expose] public section

/-! Realize second-conductor words as column families and isolate the
equality case in their capacity bound. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

def second : Z a η →ₗ[K] P K →ₗ[K] Test K :=
  (rowLinearEquiv.symm.toLinearMap.compRight K).comp (a.hyperplaneSecondConductorFamily η)

theorem eval_second (z : Z a η) (u : P K) :
    second a η z u =
      (a.secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η u)).val := by
  change rowLinearEquiv.symm (rowLinearEquiv _) = _
  exact LinearEquiv.symm_apply_apply _ _

theorem second_beta (z : Z a η) (u : P K) :
    a.toCoefficients.beta (second a η z u) =
      a.toCoefficients.alpha (vecMulVec η u) * z.val := by
  rw [eval_second,a.beta_secondConductorMatrix]
  rfl

def column (z : Z a η) (x : P K) : Col K :=
  ((mulVecBilin K K).flip x).comp (second a η z)

theorem column_eval (z : Z a η) (x u : P K) :
    column a η z x u = second a η z u *ᵥ x := rfl

theorem column_compatible (n : Normal a η) (z : Z a η) (x : P K) :
    column a η z x ∈ compatible a η := by
  intro C hc u v
  have h := a.conductorPhysicalSpace_le_jointSymmetrizer η n.nonzero
    (show rowLinearEquiv C ∈ (Phys a η).map rowLinearEquiv.toLinearMap from ⟨C,hc,rfl⟩) z u v
  rw [column_eval,column_eval,dotProduct_comm,dotProduct_comm (second a η z u *ᵥ x),
    dotProduct_mulVec,dotProduct_mulVec,eval_second,eval_second]
  apply congrArg (fun w : P K => w ⬝ᵥ x)
  simp only [ExactAlgorithm.hyperplaneSecondConductorFamily,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.comp_apply,ExactAlgorithm.secondConductorLinearFamily_apply,rowLinearEquiv_apply,
    Matrix.vecMulLinear_apply] at h
  exact h.symm

local instance : AddCommGroup (compatible a η) :=
  Submodule.addCommGroup (R := K) (M := Col K) _

def family (n : Normal a η) : Z a η →ₗ[K] P K →ₗ[K] compatible a η where
  toFun z :=
    { toFun x := ⟨column a η z x,column_compatible a η n z x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply LinearMap.ext
        intro u
        exact mulVec_add _ x y
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply LinearMap.ext
        intro u
        change second a η z u *ᵥ (c • x) = c • (second a η z u *ᵥ x)
        rw [mulVec_smul] }
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change second a η (z+w) u *ᵥ x = second a η z u *ᵥ x + second a η w u *ᵥ x
    rw [map_add,LinearMap.add_apply,add_mulVec]
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    change second a η (c • z) u *ᵥ x = c • (second a η z u *ᵥ x)
    rw [map_smul,LinearMap.smul_apply,smul_mulVec]

theorem family_apply (n : Normal a η) (z : Z a η) (x u : P K) :
    (family a η n z x).val u = second a η z u *ᵥ x := rfl

theorem family_inj (n : Normal a η) : Function.Injective (family a η n) := by
  apply (LinearMap.ker_eq_bot (f := family a η n)).mp
  apply (LinearMap.ker_eq_bot' (f := family a η n)).mpr
  intro z h
  obtain ⟨A,hA,ha⟩ := n.one
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η n.nonzero ⟨A,hA⟩
  have eq : a.toCoefficients.alpha (vecMulVec η u) = 1 :=
    (congrArg a.toCoefficients.alpha (congrArg Subtype.val hu)).trans ha
  have zero : second a η z u = 0 := by
    ext i j
    have hh : second a η z u *ᵥ Pi.single j 1 = 0 := by
      rw [← family_apply a η n,h]
      rfl
    simpa using congrFun hh i
  have e := second_beta a η z u
  rw [zero,map_zero,eq,one_mul] at e
  exact Subtype.ext e.symm

def ambient : Submodule K (P K →ₗ[K] compatible a η) := (LinearMap.applyₗ η).ker

theorem family_range (n : Normal a η) : (family a η n).range ≤ ambient a η := by
  rintro _ ⟨z,rfl⟩
  change family a η n z η = 0
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  rw [family_apply]
  have hh (x : S K) : (x ᵥ* second a η z u) ⬝ᵥ η = 0 := by
    rw [dotProduct_comm,eval_second]
    let B := a.secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η u)
    have h : x ᵥ* B.val ∈ coordinateHyperplane η :=
      (mem_matricesInto _ _).mp B.property ⟨x,rfl⟩
    exact h
  funext i
  have t := hh (Pi.single i 1)
  rw [← dotProduct_mulVec] at t
  simpa using t

theorem ambient_dim (n : Normal a η) :
    finrank K (ambient a η) ≤ 2 * finrank K (compatible a η) := by
  let W := ambient a η
  let _ : AddCommGroup (compatible a η) :=
    Submodule.addCommGroup (R := K) (M := Col K) _
  let _ : AddCommGroup W :=
    Submodule.addCommGroup (R := K) (M := P K →ₗ[K] compatible a η) _
  have kill (q : W) : Submodule.span K {η} ≤ q.val.ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr q.property
  have cap := finrank_le_annihilator_capacity (K := K) (V := P K) (W := ↥(compatible a η))
    (Z := ↥W) (Submodule.span K {η}) ⊤ W.subtype W.subtype_injective (fun _ => le_top) kill
  rw [finrank_top,finrank_span_singleton n.nonzero,show finrank K (P K) = 3 by simp [P]] at cap
  exact cap

theorem family_cap (n : Normal a η) :
    finrank K (Z a η) ≤ 2 * finrank K (compatible a η) := by
  have hi := (Submodule.finrank_mono (family_range a η n)).trans (ambient_dim a η n)
  rwa [LinearMap.finrank_range_of_inj (family_inj a η n)] at hi

theorem compatible_two [IsAlgClosed K] (w : Window a η) (he : finrank K (E a η) = 6)
    (hz : 3 ≤ finrank K (Z a η)) : finrank K (compatible a η) = 2 := by
  have low := family_cap a η w.toNormal
  have high := compatible_dim a η w he
  omega

theorem family_full [IsAlgClosed K] (w : Window a η) (he : finrank K (E a η) = 6)
    (hz : finrank K (Z a η) = 4) : (family a η w.toNormal).range = ambient a η := by
  apply Submodule.eq_of_le_of_finrank_le (family_range a η w.toNormal)
  rw [LinearMap.finrank_range_of_inj (family_inj a η w.toNormal),hz]
  have h := ambient_dim a η w.toNormal
  rwa [compatible_two a η w he (by omega)] at h

theorem second_pure (n : Normal a η)
    (full : (family a η n).range = ambient a η)
    (D : Col K) (hd : D ∈ compatible a η) (g : P K) (hg : g ∈ coordinateHyperplane η) :
    ∃ z : Z a η, ∀ u, second a η z u = vecMulVec (D u) g := by
  let q := (dotProductBilin K K g).smulRight (⟨D,hd⟩ : compatible a η)
  have hm : q ∈ ambient a η := by
    change (g ⬝ᵥ η) • (⟨D,hd⟩ : compatible a η) = 0
    rw [dotProduct_comm,show η ⬝ᵥ g = 0 from hg,zero_smul]
  rw [← full] at hm
  obtain ⟨z,hz⟩ := hm
  refine ⟨z,?_⟩
  intro u
  ext i j
  have h : second a η z u *ᵥ Pi.single j 1 = (g ⬝ᵥ Pi.single j (1 : K)) • D u := by
    rw [← family_apply a η n,hz]
    rfl
  simpa [vecMulVec,mul_comm] using congrFun h i

end
end Rank334

#print axioms Rank334.family_full

