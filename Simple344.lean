module

public import Budget344

@[expose] public section

/-! Three supported tests with columns and rows in planes supply
a nonzero simple test on every column direction of the first plane. -/
namespace Rect33
open MMRank Matrix Module Rank39 Rank344 Projection44
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem separating (H : Submodule K (Three K)) (dh : finrank K H = 2)
    (p : Three K) (hp : p ∈ H) (pn : p ≠ 0) :
    ∃ u : Three K, H ⊓ (dotProductBilin K K u).ker = Submodule.span K {p} := by
  have out : ¬ H ≤ Submodule.span K {p} := by
    intro h
    have e := Submodule.finrank_mono h
    rw [dh,finrank_span_singleton pn] at e
    omega
  obtain ⟨q,hq,qn⟩ := Set.not_subset.mp out
  obtain ⟨f,fn,sub⟩ := Submodule.exists_le_ker_of_notMem qn
  let u := (dotProductEquiv K (Fin 3)).symm f
  have eq : dotProductBilin K K u = f := (dotProductEquiv K (Fin 3)).apply_symm_apply f
  refine ⟨u,?_⟩
  rw [eq]
  symm
  have hi : H ⊓ f.ker < H :=
    lt_of_le_of_ne inf_le_left (fun e => fn ((inf_eq_left.mp e) hq))
  apply Submodule.eq_of_le_of_finrank_le
    (le_inf ((Submodule.span_singleton_le_iff_mem _ _).mpr hp) sub)
  have d := Submodule.finrank_lt_finrank_of_lt hi
  rw [dh] at d
  rw [finrank_span_singleton pn]
  exact Nat.le_of_lt_succ d

variable (a : Rect K I) (H : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) H)
    (dh : finrank K H = 2)
include hG dh

theorem simple_on (d : 3 ≤ finrank K (a.toCoefficients.supportedTests G))
    (e : finrank K (a.toCoefficients.supportedTestImage G) ≤ 2)
    (p : Three K) (hp : p ∈ H) (pn : p ≠ 0) :
    ∃ b : V K, b ≠ 0 ∧ vecMulVec p b ∈ a.toCoefficients.supportedTests G := by
  obtain ⟨u,h⟩ := separating H dh p hp pn
  let X := a.toCoefficients.supportedTests G
  let L := a.toCoefficients.supportedTestImage G
  let D : X →ₗ[K] L := ((vecMulBilin K K u).domRestrict X).codRestrict L
    (fun C => le_iSup (fun B : X => B.val.vecMulLinear.range) C ⟨u,rfl⟩)
  have kn : D.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (e.trans_lt d)
  obtain ⟨C,hc,cn⟩ := D.ker.ne_bot_iff.mp kn
  have zero : u ᵥ* C.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
  have sub : C.val.transpose ∈ matricesInto (S := Fin 4) (Submodule.span K {p}) := by
    rw [← h]
    apply (mem_matricesInto _ _).mpr
    apply le_inf ((mem_matricesInto _ _).mp (a.supportedTests_columns H G hG C))
    rintro _ ⟨x,rfl⟩
    change u ⬝ᵥ (x ᵥ* C.val.transpose) = 0
    rw [vecMul_transpose,dotProduct_mulVec,zero,zero_dotProduct]
  obtain ⟨b,hb⟩ := (transpose_mem_matricesInto_span_iff p C.val).mp sub
  change vecMulVec p b = C.val at hb
  refine ⟨b,?_,by rw [hb];exact C.property⟩
  intro z
  exact cn (Subtype.ext (hb.symm.trans ((outerProduct_eq_zero_iff p b).mpr (Or.inr z))))

end
end Rect33

#print axioms Rect33.simple_on
