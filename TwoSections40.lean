module

public import FourDual40

@[expose] public section

/-! Two independent defects give a ten-dimensional space of lifted words. Correcting a single common column into two full maps would leave eight dimensions of conductor with growth at most two. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Last.Common
variable {b : V K}

structure Twins (a : Square K I) (η : V K) where
  prep : Prepared a η
  dim : finrank K (fullZ a η) = 2
  C : Common a η
  D : Common a η
  apart : D.q ∉ Submodule.span K {C.q}

theorem twins [Infinite K] (rect : RectBound K 3 33) (A : Data a η S 4)
    (few : finrank K (fullZ a η) ≤ 2) : Nonempty (Twins a η) := by
  obtain ⟨dim,W,dw,lifts,_,_⟩ := fixed_two rect A few
  obtain ⟨q,hq,qn⟩ := W.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K W by omega))
  have notin : ¬W ≤ Submodule.span K {q} := by
    intro h
    have := (Submodule.finrank_mono h).trans_eq (finrank_span_singleton qn)
    omega
  obtain ⟨t,ht,out⟩ := Set.not_subset.mp notin
  have tn : t ≠ 0 := fun e => out (e.symm ▸ Submodule.zero_mem _)
  obtain ⟨L,hL⟩ := partial_inverse (globalDefect a η)
  let C : Common a η := ⟨q,qn,L.comp (tensor.flip q),fun f u =>
    DFunLike.congr_fun (hL _ (lifts f q hq)) u⟩
  let D : Common a η := ⟨t,tn,L.comp (tensor.flip t),fun f u =>
    DFunLike.congr_fun (hL _ (lifts f t ht)) u⟩
  exact ⟨⟨A.win.prep,dim,C,D,out⟩⟩

namespace Twins
variable (P : Twins a η)

abbrev Domain (a : Square K I) (η : V K) := Common.Domain a η × V K
def join : Domain a η →ₗ[K] (I → K) := P.C.merge.coprod P.D.σ

theorem law (w : Domain a η) (u : V K) :
    (B0 a η).mkQ (words a η u * P.join w) =
      (w.1.2 ⬝ᵥ u) • P.C.q + (w.2 ⬝ᵥ u) • P.D.q := by
  change (B0 a η).mkQ (words a η u * (P.C.merge w.1 + P.D.σ w.2)) = _
  rw [mul_add,map_add,P.C.merge_law,P.D.law]

theorem injective : Function.Injective P.join := by
  apply (injective_iff_map_eq_zero P.join).mpr
  rintro ⟨z,f⟩ h
  have zero : f = 0 := by
    by_contra fn
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
    have e := P.law (z,f) u
    change (B0 a η).mkQ (words a η u * P.join (z,f)) =
      (z.2 ⬝ᵥ u) • P.C.q + (f ⬝ᵥ u) • P.D.q at e
    rw [h,mul_zero,map_zero,dotProduct_comm f,hu,one_smul] at e
    exact P.apart (Submodule.mem_span_singleton.mpr
      ⟨-(z.2 ⬝ᵥ u),by rw [neg_smul,← eq_neg_of_add_eq_zero_right e.symm]⟩)
  subst f
  change P.C.merge z + P.D.σ 0 = 0 at h
  rw [map_zero,add_zero] at h
  exact Prod.ext (P.C.merge_inj (h.trans P.C.merge.map_zero.symm)) rfl

include P in
theorem ten : finrank K (Domain a η) = 10 := by
  unfold Domain Common.Domain
  rw [Module.finrank_prod,Module.finrank_prod,P.dim,show finrank K (V K) = 4 by simp [V]]

def measure (b s t : V K) : Domain a η →ₗ[K] Maps K :=
  (P.C.adjusted b s).coprod (P.D.read b - tensor.flip t)

theorem measure_small (b s t : V K) (hs : P.C.Corrected b s) (ht : P.D.Corrected b t) :
    (P.measure b s t).range ≤ fullMaps a η := by
  rintro _ ⟨w,rfl⟩
  exact Submodule.add_mem _ (P.C.adjusted_in b s hs w.1) (ht w.2)

theorem measure_eq (b s t : V K) (w : Domain a η) (h : P.measure b s t w = 0) (u : V K) :
    a.toCoefficients.beta.leftInverse (words a η u * P.join w) *ᵥ b =
      (w.1.2 ⬝ᵥ u) • s + (w.2 ⬝ᵥ u) • t := by
  have e := DFunLike.congr_fun h u
  change block a η (P.C.merge w.1) u *ᵥ b - (w.1.2 ⬝ᵥ u) • s +
    (block a η (P.D.σ w.2) u *ᵥ b - (w.2 ⬝ᵥ u) • t) = 0 at e
  change block a η (P.C.merge w.1 + P.D.σ w.2) u *ᵥ b = _
  rw [map_add,LinearMap.add_apply,add_mulVec]
  rw [← add_sub_add_comm] at e
  exact sub_eq_zero.mp e

theorem column_lift (out : b ∉ Submodule.span K {η}) (q : QuotB a η) (s : V K) :
    ∃ z : I → K, (B0 a η).mkQ z = q ∧ a.toCoefficients.beta.leftInverse z *ᵥ b = s := by
  obtain ⟨x,hx⟩ := (B0 a η).mkQ_surjective q
  obtain ⟨r,rb,re⟩ := unit_separate b η out
  let T := vecMulVec (a.toCoefficients.beta.leftInverse x *ᵥ b - s) r
  have inc : a.toCoefficients.beta T ∈ B0 a η := by
    refine ⟨T,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply]
    unfold T
    rw [vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ ((dotProduct_comm _ _).trans re)
  refine ⟨x-a.toCoefficients.beta T,?_,?_⟩
  · rw [map_sub,hx,show (B0 a η).mkQ (a.toCoefficients.beta T) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr inc,sub_zero]
  rw [map_sub,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective),
    sub_mulVec]
  unfold T
  rw [vecMulVec_mulVec,rb,op_smul_eq_smul,one_smul,sub_sub_cancel]

end Twins

end
end Length39.Four
