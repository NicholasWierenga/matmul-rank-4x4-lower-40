module

public import PencilFaithful40
public import ProductSixteen40

@[expose] public section

/-! Extending the pencil injection through dimension six. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Square39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open Rank38
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem pencil_faithful_six [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 6) :
    Function.Injective (pencil a η J) := by
  intro d₁ d₂ he
  apply sub_eq_zero.mp
  let d := d₁ - d₂
  have e : pencil a η J d = 0 := by rw [show d = d₁-d₂ from rfl,map_sub,he,sub_self]
  change d = 0
  have zero : raw a η J d = 0 := by
    apply LinearMap.ext
    intro v
    apply rowLinearEquiv.injective
    rw [LinearMap.zero_apply,map_zero]
    exact DFunLike.congr_fun e v
  by_contra hd
  obtain ⟨v,vn⟩ := exists_ne (0 : P3 K)
  have hdim := Length39.Small.extra_dim a η J d rect R f rd hr hd v vn (by rw [zero,LinearMap.zero_apply])
  have hs := Submodule.finrank_mono (extra_orth_all d zero)
  rw [finrank_coordinateOrthogonal,hr] at hs
  have hi := (Submodule.finrank_mono (intersection_bound a η J d rd.core.hη)).trans
    ((Submodule.finrank_map_le a.toCoefficients.gamma _).trans (fiber_four d zero rd.core.hR))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at eq
  have lo := DualGrowth.product_sixteen rd hr hz
  unfold sumSpace at hs
  omega

end
end Length39.Small

#print axioms Length39.Small.pencil_faithful_six
