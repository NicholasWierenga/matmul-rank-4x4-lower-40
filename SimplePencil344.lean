module

public import BlockBudget344

@[expose] public section

/-! A pencil of supported tests on two column and two row
directions has a nonzero simple test over an algebraically closed field. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


theorem simple_pencil [IsAlgClosed K] (a : Rect K I) (G : Set I)
    (H : Submodule K (Three K)) (dh : finrank K H = 2)
    (cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) H)
    (dx : finrank K (a.toCoefficients.supportedTests G) = 2)
    (dr : finrank K (a.toCoefficients.supportedTestImage G) = 2) :
    ∃ p : Three K, ∃ b : V K, p ≠ 0 ∧ b ≠ 0 ∧
      vecMulVec p b ∈ a.toCoefficients.supportedTests G := by
  let X := a.toCoefficients.supportedTests G
  let R := a.toCoefficients.supportedTestImage G
  obtain ⟨L,hL⟩ := (coordinateOrthogonal H).exists_isCompl
  have dl : finrank K L = 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (coordinateOrthogonal H) L
    rw [hL.sup_eq_top,hL.inf_eq_bot,finrank_top,finrank_bot,
      finrank_coordinateOrthogonal,dh,Fintype.card_fin] at e
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at e
    omega
  let B : L →ₗ[K] X →ₗ[K] R :=
    { toFun := fun v => ((vecMulBilin K K v.val).domRestrict X).codRestrict R
        (fun C => le_iSup (fun A : X => A.val.vecMulLinear.range) C ⟨v.val,rfl⟩)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro C
        apply Subtype.ext
        exact add_vecMul C.val x.val y.val
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro C
        apply Subtype.ext
        exact smul_vecMul c x.val C.val }
  have singular : ∃ v : L, ∃ C : X, v ≠ 0 ∧ C ≠ 0 ∧ B v C = 0 := by
    by_contra! none
    have nz (v : L) (C : X) (hz : B v C = 0) : v = 0 ∨ C = 0 :=
      or_iff_not_imp_left.mpr (fun vn => by_contra (fun cn => none v C vn cn hz))
    let _ : Nontrivial L := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K L)
    have hi := finrank_right_le_one_of_nonsingular_bilinear
      (show finrank K L = finrank K R from dl.trans dr.symm) B nz
    exact Nat.not_succ_le_self 1 (dx.ge.trans hi)
  obtain ⟨v,C,vn,cn,hv⟩ := singular
  have kill : v.val ᵥ* C.val = 0 := congrArg Subtype.val hv
  let T := H ⊓ (dotProductBilin K K v.val).ker
  have lt : T < H := by
    apply lt_of_le_of_ne inf_le_left
    intro e
    have mem : v.val ∈ coordinateOrthogonal H := by
      intro p hp
      change p ⬝ᵥ v.val = 0
      rw [dotProduct_comm]
      exact inf_eq_left.mp e hp
    have z : v.val ∈ coordinateOrthogonal H ⊓ L := ⟨mem,v.property⟩
    rw [hL.inf_eq_bot] at z
    exact vn (Subtype.ext z)
  have le : C.val.transpose.vecMulLinear.range ≤ T := by
    apply le_inf ((mem_matricesInto _ _).mp (a.supportedTests_columns H G cols C))
    rintro _ ⟨x,rfl⟩
    change v.val ⬝ᵥ (x ᵥ* C.val.transpose) = 0
    rw [vecMul_transpose,dotProduct_mulVec,kill,zero_dotProduct]
  have tn : T ≠ ⊥ := by
    intro h
    rw [h] at le
    have e := LinearMap.range_eq_bot.mp (eq_bot_iff.mpr le)
    apply cn
    apply Subtype.ext
    apply transpose_injective
    apply rowLinearEquiv.injective
    change rowLinearEquiv C.val.transpose = rowLinearEquiv 0
    rw [rowLinearEquiv_apply,map_zero,e]
  obtain ⟨p,hp,pn⟩ := T.ne_bot_iff.mp tn
  have eq : Submodule.span K {p} = T := by
    have h := Submodule.finrank_lt_finrank_of_lt lt
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hp)
    rw [finrank_span_singleton pn]
    omega
  obtain ⟨b,hb⟩ := (transpose_mem_matricesInto_span_iff p C.val).mp
    ((mem_matricesInto _ _).mpr (le.trans eq.ge))
  change vecMulVec p b = C.val at hb
  refine ⟨p,b,pn,?_,by rw [hb];exact C.property⟩
  exact fun e => cn (Subtype.ext (hb.symm.trans ((outerProduct_eq_zero_iff p b).mpr (.inr e))))

end
end Rect33.Low

#print axioms Rect33.Low.simple_pencil

