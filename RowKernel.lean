module

public import StrictDimension
public import Regular

@[expose] public section

/-!
If the row annihilator had the full number of dimensions allowed by
evaluation at invertible labels, it would contain a rank-one test.
The no-zero-divisor property excludes that equality case.
-/
namespace Projection44
open Matrix Module MMRank
noncomputable section

variable {K I P : Type*} [Field K] [Fintype I] [Fintype P]
variable (a : Square K I) (η : V K) (J : Matrix P (Fin 4) K)

abbrev contraction (i : I) :=
  (a.toCoefficients.physicalContraction η i).comp (mulRightLinearMap (Fin 4) K J)

abbrev evaluatedAt (i : I) := J *ᵥ (a.U i *ᵥ η)

theorem contraction_eq (i : I) (T : Matrix (Fin 4) P K) :
    contraction a η J i T = a.V i *ᵥ (T *ᵥ evaluatedAt a η J i) := by
  change a.V i *ᵥ ((T * J) *ᵥ (a.U i *ᵥ η)) = _
  rw [← mulVec_mulVec]

variable [DecidableEq P]
theorem no_rank_one (hη : η ≠ 0) (R : Matrix (Fin 4) P K) (hR : J*R=1)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (T : Matrix (Fin 4) P K) (ht : T.rank ≤ 1)
    (hc : ∀ i, contraction a η J i T ∈ Submodule.span K {η}) : T = 0 := by
  classical
  obtain ⟨x,u,rfl⟩ := exists_vecMulVec_of_rank_le_one T ht
  have hF : finrank K (coordinateHyperplane η) + 1 = 4 := hyper_dim η hη
  have hp : coordinateHyperplane η ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨z,hz,hn⟩ := Submodule.ne_bot_iff _ |>.mp hp
  let A := vecMulVec η (u ᵥ* J)
  let B := vecMulVec x z
  have hm : a.toCoefficients.alpha A ∈ Rank344.M a η :=
    ⟨_,(hyperplaneInput η (u ᵥ* J)).property,rfl⟩
  have hb : a.toCoefficients.beta B ∈ B0 a η := by
    refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [Matrix.vecMulLinear_apply,show B = vecMulVec x z from rfl,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hz
  have he : a.toCoefficients.alpha A * a.toCoefficients.beta B = 0 := by
    funext i
    obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp (hc i)
    change c • η = a.toCoefficients.physicalContraction η i (vecMulVec x u * J) at hc'
    rw [vecMulVec_mul] at hc'
    change a.toCoefficients.alpha (vecMulVec η (u ᵥ* J)) i *
      a.toCoefficients.beta (vecMulVec x z) i = 0
    rw [← Coefficients.physicalContraction_rankOne,← hc',dotProduct_smul,
      dotProduct_comm,show η ⬝ᵥ z = 0 from hz,smul_zero]
  rcases hnz _ hm _ hb he with ha | hb'
  · have h0 : A = 0 := a.alpha_injective (ha.trans (map_zero _).symm)
    have hu := ((outerProduct_eq_zero_iff _ _).mp h0).resolve_left hη
    have he' := congrArg (fun y => y ᵥ* R) hu
    have hu0 : u = 0 := by simpa only [vecMul_vecMul,hR,vecMul_one,zero_vecMul] using he'
    exact (outerProduct_eq_zero_iff _ _).mpr (Or.inr hu0)
  · have h0 : B = 0 := a.beta_injective (hb'.trans (map_zero _).symm)
    have hx := ((outerProduct_eq_zero_iff _ _).mp h0).resolve_right hn
    exact (outerProduct_eq_zero_iff _ _).mpr (Or.inl hx)

theorem line_kernel_small [Nonempty P] (hη : η ≠ 0) (hreg : regular a η)
    (R : Matrix (Fin 4) P K) (hR : J*R=1)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (S : Submodule K (Matrix (Fin 4) P K →ₗ[K] V K))
    (hs : ∀ i, contraction a η J i ∈ S) :
    finrank K (lineKernel η S) < Fintype.card P := by
  classical
  let W := lineKernel η S
  let t := evaluatedAt a η J
  let G := {i | η ∈ (a.V i).mulVecLin.range}
  obtain ⟨B,hB,_,hspan,hi⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K t)
    (Set.empty_subset G)
  have hid : LinearIndependent K (fun j : B => t j.val) := hi
  have hbound := hid.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hbound
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ hη
  let e : W →ₗ[K] (B → K) := LinearMap.pi fun i =>
    (dotProductBilin K K z).comp ((contraction a η J i.val).domRestrict W)
  have line (T : W) (i : I) : contraction a η J i T.val ∈ Submodule.span K {η} :=
    (lineKernel_iff η S T.val).mp T.property _ (hs i)
  have zero (T : W) (i : B) (h : e T i = 0) : T.val *ᵥ t i.val = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line T i.val)
    change z ⬝ᵥ contraction a η J i.val T.val = 0 at h
    rw [← hc,dotProduct_smul,hz,smul_eq_mul,mul_one] at h
    apply hreg i.val (hB i.property)
    rw [map_zero]
    change a.V i.val *ᵥ (T.val *ᵥ t i.val) = 0
    rw [← contraction_eq,← hc,h,zero_smul]
  have hinj : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro T he
    have killed : Submodule.span K (t '' B) ≤ T.val.mulVecLin.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi',rfl⟩
      exact zero T ⟨i,hi'⟩ (congrFun he _)
    have vanish (i : I) : contraction a η J i T.val = 0 := by
      by_cases hg : i ∈ G
      · have ht : T.val *ᵥ t i = 0 := killed (hspan ⟨i,hg,rfl⟩)
        rw [contraction_eq,ht,mulVec_zero]
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line T i)
      have hc0 : c = 0 := by
        by_contra h
        apply hg
        change η ∈ (a.V i).mulVecLin.range
        apply (Submodule.smul_mem_iff _ h).mp
        rw [hc,contraction_eq]
        exact ⟨_,rfl⟩
      rw [← hc,hc0,zero_smul]
    have hall (i : I) : a.toCoefficients.physicalContraction η i (T.val*J) = 0 := vanish i
    have eq := a.physicalContraction_reconstruction η (T.val*J) z
    have ht : T.val * J = 0 := by simpa [hall,hz] using eq.symm
    apply Subtype.ext
    change T.val = 0
    rw [← Matrix.mul_one T.val,← hR,← Matrix.mul_assoc,ht,Matrix.zero_mul]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  by_contra! hlarge
  have hcard : Fintype.card B = Fintype.card P := le_antisymm hbound (hlarge.trans hdim)
  have hspan' : Submodule.span K (t '' B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Set.image_eq_range,finrank_span_eq_card hid,Module.finrank_fintype_fun_eq_card,hcard]
  have sur : Function.Surjective e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card]
      exact le_antisymm hdim (hbound.trans hlarge))).mp hinj
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ Fintype.card_pos (α := P))
  obtain ⟨T,hT⟩ := sur (Pi.single i 1)
  let L := Submodule.span K {T.val *ᵥ t i.val}
  have sub : Submodule.span K (t '' B) ≤ L.comap T.val.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    by_cases h : (⟨j,hj⟩ : B) = i
    · have hji : j = i.val := congrArg Subtype.val h
      rw [hji]
      exact Submodule.subset_span (Set.mem_singleton _)
    · have hv := zero T ⟨j,hj⟩ (by rw [hT,Pi.single_eq_of_ne h])
      change T.val *ᵥ t j ∈ L
      rw [show T.val *ᵥ t j = 0 from hv]
      exact L.zero_mem
  have small : T.val.rank ≤ 1 := by
    have hr : T.val.mulVecLin.range ≤ L := by
      rintro _ ⟨x,rfl⟩
      exact sub (by rw [hspan']; trivial : x ∈ Submodule.span K (t '' B))
    apply (Submodule.finrank_mono hr).trans
    by_cases h : T.val *ᵥ t i.val = 0
    · unfold L
      rw [h,Submodule.span_zero_singleton,finrank_bot]
      exact Nat.zero_le _
    · exact (finrank_span_singleton h).le
  have ht : T = 0 := Subtype.ext (no_rank_one a η J hη R hR hnz T.val small (line T))
  have h1 := congrFun hT i
  simp [ht] at h1

end
end Projection44
