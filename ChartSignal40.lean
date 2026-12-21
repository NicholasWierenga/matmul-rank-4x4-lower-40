module

public import SignalCost40

@[expose] public section

/-! Three independent full maps without a rank-one member give a nonsingular cubic pencil on every generic chart. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart Length39.Small
variable {I : Type*} [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {Q : Test K}
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

omit [FiniteDimensional K H] in
theorem signal [CharZero K] [IsAlgClosed K] {R : H →ₗ[K] Rect K}
    (ok : AllRows R a η J) (rect : RectBound K 3 33)
    (rd : Ready a η J Q f) (hr : Fintype.card I = 39) (hz : finrank K (Z3 a η J) = 4)
    (small : finrank K (symmSpace R) ≤ 3) : Signal (symmSpace R) (pencil a η J) := by
  have big : 2 ≤ finrank K (D3 a η J) := by
    have dz := (projected_budget rd.core hr).1
    omega
  refine ⟨small,big,?_,?_,pencil_faithful rect rd hr hz.le,signal_cost ok rect rd hr big⟩
  · rintro d _ ⟨u,rfl⟩
    exact ok.projected_sym rd.core.hη _ (Y a η J d u).property
  exact fun d => pencil_sym _ _ _ rd.core.hη _ ⟨d,rfl⟩

omit [FiniteDimensional K H] in
theorem chart_balances {c : I → Kˣ} (fn : f ≠ 0)
    (rd : Ready (a.rescale c) η J Q f) (sub : T.range ≤ fullMaps a η) :
    AllRows (pull T J.vecMulLinear) (a.rescale c) η J := by
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro u
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  intro h
  have mem : restrict f (T h) ∈ projectedMaps a η f :=
    mapped_full a η f ⟨_,sub ⟨h,rfl⟩,rfl⟩
  exact balances fn rd P (fun _ => rfl) _ mem

theorem specialize [CharZero K] [IsAlgClosed K]
    {c : I → Kˣ} (fn : f ≠ 0) (rd : Ready (a.rescale c) η J Q f)
    (hr : Fintype.card I = 39) (rect : RectBound K 3 33)
    (hz : finrank K (atZ a η f) = 4)
    (sub : T.range ≤ fullMaps a η) (P : Physical T)
    (gen : Typical T f) (rank : ∀ i, i ≠ 0 → 2 ≤ finrank K (T i).range) :
    Signal (symmSpace (pull T J.vecMulLinear)) (pencil (a.rescale c) η J) := by
  have small := P.three_sym gen rank J.vecMulLinear (rows_inj _ _ rd.core.hR)
    (chart_image _ fn _ _ rd.core.hR rd.hf)
  exact signal (chart_balances fn rd sub) rect rd hr ((projected_dimension _ _ _ _ _ _ rd fn).trans hz) small

end
end Length39.Four.Relations
