module

public import Carrier334

@[expose] public section

/-! From each nonzero pencil value, select a contributing label.
Its invariant kernel line is killed at another value F. The reference
operator at F therefore has rank at most one. -/
namespace Rank334.Anchor
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Alg K I} {L : PencilSpace K} (p : Anchor a L)
    (h : Dense (Chosen a L 3)) (hr : Fintype.card I = 26)
include h hr

theorem line_of_carrier (D : Col K) (hd : D ∈ L.space)
    (i : I) (c : p.Carries D i) :
    ∃ q : P K, q ≠ 0 ∧ q ∈ (a.U i).mulVecLin.ker ∧ q ∈ (p.A D).range ∧ p.A D q ≠ 0 ∧
      ∀ F ∈ L.space, p.A F q ∈ Submodule.span K {q} := by
  have b := p.both h hr D hd i c
  have rk := (a.U i).mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank K (a.U i).mulVecLin.range = 2 from b.left,
    show finrank K (P K) = 3 by simp [P]] at rk
  have n : (a.U i).mulVecLin.ker ≠ ⊥ :=
    Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨q,hq,qn⟩ := (a.U i).mulVecLin.ker.ne_bot_iff.mp n
  obtain ⟨eig,nz,mem⟩ := p.eigen h hr D hd i c q hq qn
  exact ⟨q,qn,hq,mem,nz,eig⟩

theorem pick_drop (D : Col K) (hd : D ∈ L.space) (dn : D ≠ 0) :
    ∃ F ∈ L.space, F ≠ 0 ∧ finrank K (p.A F).range ≤ 1 ∧
      ∃ q ∈ (p.A D).range, q ≠ 0 ∧ p.A F q = 0 := by
  let x : P K := Pi.single 0 1
  have xn : x ≠ 0 := by intro e;have z := congrFun e 0;simp [x] at z
  obtain ⟨i,y,out⟩ := p.outside D hd dn x xn
  obtain ⟨q,qn,_,mem,nz,eig⟩ := p.line_of_carrier h hr D hd i ⟨x,y,out⟩
  let _ : AddCommGroup L.space :=
    Submodule.addCommGroup (R := K) (M := Col K) _
  let T := ((LinearMap.applyₗ q).comp p.A).domRestrict L.space
  have sub : T.range ≤ Submodule.span K {q} := by
    rintro _ ⟨F,rfl⟩
    exact eig F.val F.property
  have small := Submodule.finrank_mono sub
  rw [finrank_span_singleton qn] at small
  have r := T.finrank_range_add_finrank_ker
  rw [L.dim] at r
  have kn : T.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨F,hF,fn⟩ := T.ker.ne_bot_iff.mp kn
  have zero : p.A F.val q = 0 := hF
  refine ⟨F.val,F.property,fun e => fn (Subtype.ext e),?_,q,mem,qn,zero⟩
  by_contra! high
  have eq : (p.A F.val).range = p.X :=
    Submodule.eq_of_le_of_finrank_le (p.into _) (p.dim.le.trans high)
  have hq : q ∈ (p.A F.val).ker := zero
  rw [p.kernel _ eq] at hq
  exact nz (mix_kernel a p.i p.t D hq)

theorem all_drop (D : Col K) (hd : D ∈ L.space) (lo : finrank K (p.A D).range ≤ 1)
    (F : Col K) (hf : F ∈ L.space) (low : finrank K (p.A F).range ≤ 1)
    (q : P K) (mem : q ∈ (p.A D).range) (qn : q ≠ 0) (z : p.A F q = 0)
    (i : I) (c : p.Carries D i) (x : P K) :
    finrank K (mix a i x F).range ≤ 1 := by
  have line : Submodule.span K {q} = (p.A D).range :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
      (lo.trans_eq (finrank_span_singleton qn).symm)
  have kill : (p.A D).range ≤ (p.A F).ker := by
    rw [← line]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr z
  obtain ⟨r,rn,rk,rm,_⟩ := p.line_of_carrier h hr D hd i c
  obtain ⟨k,e⟩ := p.standard h i x
  obtain ⟨b,eb⟩ := e F hf
  have zero := LinearMap.mem_ker.mp (mix_kernel a i x F rk)
  rw [eb,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.mem_ker.mp (kill rm),smul_zero,zero_add] at zero
  have bn := (smul_eq_zero.mp zero).resolve_right rn
  rw [eb,bn,zero_smul,add_zero]
  apply (Submodule.finrank_mono _).trans low
  rintro _ ⟨v,rfl⟩
  exact (p.A F).range.smul_mem k ⟨v,rfl⟩

end
end Rank334.Anchor

#print axioms Rank334.Anchor.all_drop
#print axioms Rank334.Anchor.pick_drop
