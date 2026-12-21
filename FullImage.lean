module

public import SixPoints

@[expose] public section

/-! The dimension equalities force every test in the four-dimensional
kernel of projection into the physical space. This gives full support.
We also check that changes of normalization preserve the six witnesses. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem kernel_inside (R : Test K) (hR : J*R=1)
    (he : finrank K (E3 a η J) = 8) (hb : finrank K (projected a η J) = 4) :
    (mulLeftLinearMap (Fin 4) K J).ker ≤ physical a η J := by
  let f := mulLeftLinearMap (Fin 4) K J
  let S := physical a η J
  let U := (f.domRestrict S).ker.map S.subtype
  have sub : U ≤ f.ker := by rintro _ ⟨X,hx,rfl⟩; exact hx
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
  have dim : finrank K S = 8 := (finrank_conductorPhysicalSpace _ a.gamma_injective _).trans he
  have du : finrank K U = 4 := by
    have ht := (f.domRestrict S).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,dim] at ht
    change finrank K (S.map f) = 4 at hb
    rw [hb] at ht
    rw [show U = (f.domRestrict S).ker.map S.subtype from rfl,Submodule.finrank_map_subtype_eq]
    exact Nat.add_left_cancel (show 4 + finrank K (f.domRestrict S).ker = 4 + 4 from ht)
  have eq := Submodule.eq_of_le_of_finrank_le sub (hk.trans_eq du.symm)
  change f.ker ≤ S
  rw [← eq]
  rintro _ ⟨X,_,rfl⟩
  exact X.property

theorem support_D (R : Test K) (hR : J*R=1)
    (he : finrank K (E3 a η J) = 8) (hb : finrank K (projected a η J) = 4)
    (f : V K) (hk : J *ᵥ f = 0) (hf : ∀ i, a.W i *ᵥ f ≠ 0) :
    ∀ i, active (D3 a η J) i := by
  intro i
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ (hf i)
  have mem : vecMulVec f s ∈ physical a η J := by
    apply kernel_inside a η J R hR he hb
    change J * vecMulVec f s = 0
    rw [mul_vecMulVec,hk,zero_vecMulVec]
  by_contra h
  have hz : E3 a η J ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro x _ y hy
    have hy0 : y i = 0 := by_contra (fun h' => h ⟨y,hy,h'⟩)
    change x i * y i = 0
    rw [hy0,mul_zero]
  have heq : trace (a.W i * vecMulVec f s) = 0 := hz mem
  rw [mul_vecMulVec,trace_vecMulVec] at heq
  simp [hs,dotProduct_comm (a.W i *ᵥ f) s] at heq

theorem distinguish (R : Test K) (fr : Frame a η J R)
    (hdir : MatrixDirectionGeneric a.U η) (hr : Fintype.card I ≤ 36) :
    ∀ i j, (∀ m ∈ M3 a η J, m i = m j) → a.U i = a.U j := by
  classical
  intro i j h
  have small : evaluated a η {i,j} ≠ ⊤ := by
    intro ht
    have hle := finrank_span_le_card (R := K) ((pts a η) '' ({i,j} : Set I))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hle
    have cap := hle.trans ((Set.ncard_image_le (f := pts a η) (s := {i,j})).trans
      (Set.ncard_insert_le i {j}))
    change finrank K (evaluated a η {i,j}) ≤ ({j} : Set I).ncard + 1 at cap
    rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Set.ncard_singleton] at cap
    contradiction
  have he : J *ᵥ pts a η i = J *ᵥ pts a η j := by
    funext k
    have hd := h (word a η J (Pi.single k 1)) ⟨_,rfl⟩
    rw [value,value,← dotProduct_mulVec,← dotProduct_mulVec,
      single_dotProduct,single_dotProduct,one_mul,one_mul] at hd
    exact hd
  let x : evaluated a η {i,j} := ⟨pts a η i,Submodule.subset_span ⟨i,by simp,rfl⟩⟩
  let y : evaluated a η {i,j} := ⟨pts a η j,Submodule.subset_span ⟨j,by simp,rfl⟩⟩
  have hxy : x = y := fr.hg _ small he
  exact separated_labels _ _ fr.hη (M_sub _ _ _ fr.h1) hdir hr i j
    (congrArg Subtype.val hxy)

theorem final_chart [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 36) :
    ∃ b : Square K I, ∃ B R f A, Frame b η B R ∧ MatrixDirectionGeneric b.U η ∧
      B *ᵥ f = 0 ∧ (∀ i, b.W i *ᵥ f ≠ 0) ∧ Set.ncard A ≤ 6 ∧
      detects (evaluatedAt b η B) A := by
  obtain ⟨B,R,f,A,hR,hg,hs,hf,hw,hA,off⟩ := choose_projection a η prep hr
  obtain ⟨u,hu⟩ := nonzero_words a η B prep.hη prep.h1 hg
  let c : I → Kˣ := fun i => Units.mk0 _ (hu i)
  let k := fun i => ((c i)⁻¹ : Kˣ).val
  have hk : ∀ i, k i ≠ 0 := fun _ => Units.ne_zero _
  have fr : Frame (a.rescale c) η B R := by
    refine ⟨prep.hη,(matrixColumnGeneric_smul_iff a.U k hk η).mpr prep.hgen,
      prep.hreg,(fun i => (prep.hn i).2.1),hR,?_,?_,?_,?_⟩
    · intro G
      rw [eval_rescale]
      exact hg G
    · intro G
      rw [core_rescale]
      exact hs G
    · refine ⟨u,?_⟩
      funext i
      change (a.toCoefficients.rescale c).alpha (vecMulVec η (u ᵥ* B)) i = 1
      rw [Coefficients.alpha_rescale]
      change ((c i)⁻¹ : Kˣ).val * (c i).val = 1
      simp
    · have he : Rank344.M (a.rescale c) η =
          (Rank344.M a η).map (coordinateScale (fun i => (c i)⁻¹)).toLinearMap :=
        a.toCoefficients.alphaOn_rescale c _
      rw [he]
      exact (coordinateScale_no_zero_divisors_iff _ _ _).mpr prep.hnz
  refine ⟨a.rescale c,B,R,f,A,fr,direction_scale a.U η prep.hdir k hk,hf,?_,hA,?_⟩
  · intro i
    change ((c i).val • a.W i) *ᵥ f ≠ 0
    rw [smul_mulVec]
    exact smul_ne_zero (Units.ne_zero _) (hw i)
  · have he : evaluatedAt (a.rescale c) η B = fun i => k i • evaluatedAt a η B i := by
      funext i
      change B *ᵥ ((k i • a.U i) *ᵥ η) = k i • (B *ᵥ (a.U i *ᵥ η))
      rw [smul_mulVec,mulVec_smul]
    rw [he]
    exact detects_smul _ _ off k hk

end
end Projection44
