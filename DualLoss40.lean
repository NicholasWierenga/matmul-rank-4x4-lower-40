module

public import NoDual26
public import NoThreeStrand40

@[expose] public section

/-! If the projected column maps are obtained from full ones,
then the dual tests must lose at least one dimension on this
chart. Otherwise every projected second word extends to the
full conductor by exactness in the other two factors. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth DefectRatio Length39.Section Length39.Section.System
open Length39.Projected High39.Tests
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
variable {H : Submodule K (V K)} {D : Submodule K (Maps K)}


def Recovers (a : Square K I) (η f : V K) :=
  Function.Injective ((restrictDual (coordinateHyperplane f).subtype).domRestrict
    (dualTest a η).range)

theorem full_read {F : Maps K} (hF : F ∈ fullMaps a η) (p : V K) :
    singleRead p F ∈ (dualTest a η).range := by
  obtain ⟨W,hW,e⟩ := read_pure a η (fullZ a η) (LinearMap.id : End K (V K))
    (fun y hy u => beta_realize a η ⟨y,hy⟩ u) p hF
  exact (show W = singleRead p F from e) ▸ hW

theorem agreement (h : Recovers a η f) {y : I → K} (hy : y ∈ atZ a η f)
    {θ : V K} {F : Maps K} (hF : F ∈ fullMaps a η)
    (same : restrict f F = restrict f (High39.Last.columns a η y θ)) (p u : V K) :
    gammaOut a (a.toCoefficients.alpha (vecMulVec θ p) * (words a η u * y)) =
      vecMulVec (F u) p := by
  let x := y * a.toCoefficients.alpha (vecMulVec θ p)
  have eq : dualTest a η x = singleRead p F := by
    refine congrArg Subtype.val (@h ⟨_,⟨x,rfl⟩⟩ ⟨_,full_read hF p⟩ ?_)
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro b
    have e : F v.val = block a η y v.val *ᵥ θ := DFunLike.congr_fun same v
    change rowLinearEquiv (gammaOut a (words a η v.val * (y * a.toCoefficients.alpha (vecMulVec θ p)))) b =
      (F v.val ⬝ᵥ b) • p
    rw [← mul_assoc,← block_beta a η hy v.property,mul_comm,gammaOut_mul,rowLinearEquiv_apply,
      vecMulLinear_apply,mul_vecMulVec,vecMul_vecMulVec,dotProduct_comm,e]
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro b
  rw [mul_comm,mul_assoc]
  change dualTest a η x u b = _
  rw [eq,rowLinearEquiv_apply,vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
  rfl

theorem all_words (hr : Fintype.card I = 39) {q : I → K}
    (h : ∀ θ : V K, ∃ s, ∀ p,
      gammaOut a (a.toCoefficients.alpha (vecMulVec θ p) * q) = vecMulVec s p) :
    ∃ B, a.toCoefficients.beta B = q := by
  let r : V K := Pi.single 0 1
  let T := ((mulVecBilin K K).flip r).comp ((gammaOut a).comp ((LinearMap.mulRight K q).comp
    (a.toCoefficients.alpha.comp ((vecMulVecBilin K K).flip r))))
  let B := T.toMatrix'
  have eval (θ p : V K) :
      gammaOut a (a.toCoefficients.alpha (vecMulVec θ p) * q) = B * vecMulVec θ p := by
    obtain ⟨s,eq⟩ := h θ
    have hit : B *ᵥ θ = s := by
      rw [show B *ᵥ θ = T θ from LinearMap.toMatrix'_mulVec _ _]
      change gammaOut a (a.toCoefficients.alpha (vecMulVec θ r) * q) *ᵥ r = s
      rw [eq,vecMulVec_mulVec]
      simp [r]
    rw [eq,mul_vecMulVec,hit]
  refine ⟨B,sub_eq_zero.mp ?_⟩
  apply DoubleColumn.no_relation (a:=a) hr
  intro C
  have sum : C = ∑ i, vecMulVec (fun j => C j i) (Pi.single i 1) := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
  rw [sum,map_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_sub,map_sub,eval,gammaOut_mul,sub_self]

theorem restored (p : Prepared a η) (hr : Fintype.card I = 39)
    (fn : f ≠ 0) (h : Recovers a η f)
    (eq : (fullMaps a η).map (restrict f) = projectedMaps a η f) :
    atZ a η f ≤ fullZ a η := by
  intro y hy
  apply (fullZ_iff _ _ p.hη y).mpr
  intro u
  have diag (θ : V K) : ∃ s, ∀ t,
      gammaOut a (a.toCoefficients.alpha (vecMulVec θ t) * (words a η u * y)) =
      vecMulVec s t := by
    obtain ⟨F,hF,same⟩ := eq.ge (projected_in hy θ)
    exact ⟨F u,fun t => agreement h hy hF same t u⟩
  obtain ⟨B,eB⟩ := all_words hr diag
  refine ⟨B,FiveVar.Twins.into ?_,eB⟩
  have dh : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  obtain ⟨r,hr',rn⟩ := (coordinateHyperplane f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by rw [dh];decide))
  rw [← global_fibre] at hy
  have quiet := kill p hy u r hr'
  change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) * (words a η u * y)) = 0 at quiet
  rw [← eB,gammaOut_mul,mul_vecMulVec] at quiet
  exact ((outerProduct_eq_zero_iff _ _).mp quiet).resolve_right rn

theorem lose (p : Prepared a η) (hr : Fintype.card I = 39)
    (fn : f ≠ 0) (jump : finrank K (fullZ a η) < finrank K (atZ a η f))
    (eq : (fullMaps a η).map (restrict f) = projectedMaps a η f) :
    finrank K (chartSpan a η f) < finrank K (dualTest a η).range := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let _ : AddCommGroup (Space K (coordinateHyperplane f)) := LinearMap.addCommGroup
  let R := restrictDual (coordinateHyperplane f).subtype
  let T := (dualTest a η).range
  have bot : T ⊓ R.ker ≠ ⊥ := by
    intro e
    apply jump.not_ge
    apply Submodule.finrank_mono
    apply restored p hr fn _ eq
    intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (show T ⊓ R.ker ≤ ⊥ from e.le)
    exact ⟨(show x.val - y.val ∈ T from T.sub_mem x.property y.property),
      LinearMap.mem_ker.mpr ((map_sub R _ _).trans (sub_eq_zero.mpr h))⟩
  have pos := Submodule.one_le_finrank_iff.mpr bot
  have d := count_kernel (K:=K) (X:=Double K) (Z:=Space K (coordinateHyperplane f)) R T
  change finrank K (T.map R) < finrank K T
  omega

end
end Length39.FiveJump
#print axioms Length39.FiveJump.lose
