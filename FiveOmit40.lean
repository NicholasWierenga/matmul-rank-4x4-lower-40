module

public import SupportedOne40
public import DualTwentySeven

@[expose] public section

/-! A supported direction takes at least five labels. On the
zero set of a projected argument with three omissions, no
direction can remain supported away from those omissions. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

variable [Infinite K]

theorem core_five (rect : RectBound K 3 33) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (H : Set I) (p : V K) (pn : p ≠ 0)
    (hp : p ∈ groupCore a H) : 5 ≤ H.ncard := by
  by_contra! few
  let D : V K →ₗ[K] M4 K := vecMulVecBilin K K p
  have inj : Function.Injective D := (injective_iff_map_eq_zero _).mpr
    (fun y h => ((outerProduct_eq_zero_iff p y).mp h).resolve_left pn)
  have sub : D.range ≤ Submodule.span K (a.U '' H) := by
    rintro _ ⟨x,rfl⟩
    exact hp x
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]]
        exact (a.finrank_span_coefficients_le_ncard H).trans (Nat.le_of_lt_succ few))
  have small := line_two a rect hn hr.le H _ (finrank_span_singleton pn) (by
    intro i hi
    obtain ⟨v,hv⟩ := eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨y,rfl⟩
    change vecMulVec p v = a.U i at hv
    rw [vecMulLinear_apply,vecMul_transpose,← hv,vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  exact pn (no_three a H (small.trans (by decide)) p hp)

theorem core_omit (rect : RectBound K 3 33) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (mx : Maximal a η)
    (G O : Set I) (small : finrank K (evaluated a η G) ≤ 2)
    (sub : O ⊆ G) (hO : O.ncard = 3) :
    finrank K (groupCore a (G \ O)) = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro p hp
  rw [Submodule.mem_bot]
  by_contra pn
  have lower := core_five rect hn hr _ _ pn hp
  have diff := Set.ncard_sdiff_add_ncard_of_subset sub
  have high : 8 ≤ G.ncard := by omega
  have mem : p ∈ groupCore a G := by
    intro x
    exact Submodule.span_mono (Set.image_mono Set.sdiff_subset) (hp x)
  have pos := Submodule.one_le_finrank_iff.mpr ((groupCore a G).ne_bot_iff.mpr ⟨p,mem,pn⟩)
  have dc := le_antisymm (Four.group_small hn hr mx small) pos
  have bound := Four.split_columns rect hn hr mx small dc high
  have one := Four.supported_one rect hn hr mx small
  omega


end
end Length39.FiveFour

#print axioms Length39.FiveFour.core_omit
