module

public import UnionRank344
public import Axes344

@[expose] public section

/-! A single residual condition forces a relation among the four
labels outside the common pair. Their first span has dimension at most
three, so the common pair would have to meet all three column modules. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}


theorem partial_bound (G : Set I) (C : Left (K:=K))
    (act : G ⊆ support a C) (B : M4 K)
    (zero : C * B = 0)
    (outside : ∀ i ∉ G, a.toCoefficients.beta B i * a.toCoefficients.gamma C i = 0)
    (nz : restrictedBeta a G B ≠ 0) :
    finrank K (Submodule.span K (a.U '' G)) + 1 ≤ G.ncard := by
  have sub : Submodule.span K (a.U '' G) ≤ (weightedU a G C).range := by
    rw [weightedU,Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply (Submodule.smul_mem_iff _ (show a.toCoefficients.gamma C i ≠ 0 from act hi)).mp
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have eq : weightedU a G C (restrictedBeta a G B) = 0 := by
    rw [← zero,a.rotate.exact_formula]
    simp only [weightedU,Fintype.linearCombination_apply,smul_smul]
    symm
    apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
    intro i hi
    change (a.toCoefficients.beta B i * a.toCoefficients.gamma C i) • a.U i = 0
    rw [outside i hi,zero_smul]
  have pos := Submodule.one_le_finrank_iff.mpr
    ((weightedU a G C).ker.ne_bot_iff.mpr ⟨_,LinearMap.mem_ker.mpr eq,nz⟩)
  have dim := (weightedU a G C).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at dim
  exact (Nat.add_le_add (Submodule.finrank_mono sub) pos).trans dim.le

variable {H : Submodule K (Three K)} {b : V K} {E : Basis3 K}
    (D : Triad a η H b E)
    [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)
include D hr n z safe

theorem light_rank (j : Fin 3) :
    finrank K (Submodule.span K (a.U '' (group a E b j \ dark a η H))) ≤ 3 := by
  let G := group a E b j
  let S := dark a η H
  let N := G \ S
  let L := Submodule.span K {b}
  let T := includeRow L
  obtain ⟨ds,count⟩ := tight_groups D hr n z safe
  have dg := (count j).2
  have dn : N.ncard = 4 := by
    have q := Set.ncard_sdiff_add_ncard_of_subset (count j).1
    unfold N G S
    omega
  have odd : (projectBeta a G T).range ≠ ⊥ := by
    intro bot
    have low := restore_zero a G T (projectRow L) hr (chart_id L (finrank_span_singleton D.bn)).1 bot
    unfold G at low
    omega
  obtain ⟨_,⟨A,rfl⟩,an⟩ := (projectBeta a G T).range.ne_bot_iff.mp odd
  let B := T * A
  have dark_vanish (i : I) (hi : i ∈ S) : a.toCoefficients.beta B i = 0 :=
    dark_zero D hr n z i hi A
  have nz : restrictedBeta a N B ≠ 0 := by
    intro e
    apply an
    funext i
    by_cases k : i.val ∈ S
    · exact dark_vanish _ k
    exact congrFun e ⟨i.val,i.property,k⟩
  have prod : test E b j * B = 0 := by
    have van : b ᵥ* T = 0 := (chart_id L (finrank_span_singleton D.bn)).2.le
      (Submodule.mem_span_singleton_self _)
    change vecMulVec (axis E j) b * (T * A) = 0
    rw [← Matrix.mul_assoc,vecMulVec_mul,van]
    simp
  have outside (i : I) (hi : i ∉ N) :
      a.toCoefficients.beta B i * a.toCoefficients.gamma (test E b j) i = 0 := by
    by_cases k : i ∈ S
    · rw [dark_vanish i k,zero_mul]
    exact mul_eq_zero.mpr (.inr (by_contra fun e => hi ⟨e,k⟩))
  have cap := partial_bound N (test E b j) (fun _ hi => hi.1) B prod outside nz
  rw [dn] at cap
  exact Nat.le_of_succ_le_succ cap

theorem triad_impossible : False := by
  let S := dark a η H
  let U := Submodule.span K (a.U '' S)
  have hit (j : Fin 3) : fixedColumnSpace (Q:=Fin 4) (axis E j) ⊓ U ≠ ⊥ := by
    apply meets U _ _ (light_rank D hr n z safe j)
    · rw [finrank_fixedColumnSpace (axis_nonzero E j),Fintype.card_fin]
    have sub := a.fixedColumnSpace_le_span_of_gamma_supported (group a E b j) (axis E j) b D.bn
      (fun i hi => not_not.mp hi)
    apply sub.trans
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,h,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,⟨hi,h⟩,rfl⟩)
  have cap := (a.finrank_span_coefficients_le_ncard S).trans (dark_size D hr n z)
  exact Nat.not_succ_le_self 2 ((axes_big E U hit).trans cap)

omit D in
theorem exclude_eighteen (four : finrank K (planeValues a η) = 4)
    (dim : finrank K (dualTest a η).range = 18) : False := by
  obtain ⟨H,b,E,⟨data⟩⟩ := triad hr n z four dim
  exact triad_impossible data hr n z safe

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.exclude_eighteen

