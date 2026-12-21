module

public import Decomposable39

@[expose] public section

/-! The labels absent from the decomposable word have their
middle columns in a common plane. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


namespace Decomposable
variable (A : Decomposable a η)

include A in
theorem few_inactive [Infinite K] (y : coordinateHyperplane η) (yn : y ≠ 0) :
    {i | middle a η i y = 0}.ncard ≤ 7 := by
  let G := {i | middle a η i y = 0}
  let L := secondCols a G
  have sub : L ≤ coordinateHyperplane y.val := by
    apply iSup_le
    intro i
    rintro _ ⟨x,rfl⟩
    change y.val ⬝ᵥ (a.V i.val *ᵥ x) = 0
    rw [dotProduct_mulVec,show y.val ᵥ* a.V i.val = 0 from i.property,zero_dotProduct]
  have col (i : I) (hi : i ∈ G) : (a.V i).transpose ∈ matricesInto (S:=Fin 4) L := by
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    exact (le_iSup (fun j : G => (a.V j.val).mulVecLin.range) ⟨i,hi⟩) ⟨x,rfl⟩
  have ht : finrank K (coordinateHyperplane y.val) + 1 = 4 := hyper_dim _ (show y.val ≠ 0 from fun h => yn (Subtype.ext h))
  have sz : finrank K (coordinateHyperplane y.val) = 3 := Nat.add_right_cancel ht
  have low : finrank K L ≤ 2 := by
    by_contra! high
    have eq := Submodule.eq_of_le_of_finrank_le sub (sz.le.trans high)
    have mem : η ∈ L := eq.ge ((dotProduct_comm y.val η).trans (show η ⬝ᵥ y.val = 0 from y.property))
    have all : L = ⊤ := A.generic G mem
    have e := Submodule.finrank_mono sub
    rw [all,finrank_top,show finrank K (V K) = 4 by simp [V]] at e
    exact (by decide : ¬ (4 : ℕ) ≤ 3) (e.trans sz.le)
  have hn := A.prep.hn
  have nz : a.rotate.toCoefficients.NonzeroTerms := fun i =>
    ⟨(hn i).2.1,(hn i).2.2,(hn i).1⟩
  by_cases h : finrank K L = 2
  · exact Length39.plane_count a.rotate nz A.size.le G L h col
  by_cases p : finrank K L = 1
  · exact (Length39.line_count a.rotate nz A.size.le G L p col).trans (by decide)
  have zero := Submodule.finrank_eq_zero.mp (show finrank K L = 0 by omega)
  have empty : G = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply (hn i).2.1
    apply transpose_injective
    apply rowLinearEquiv.injective
    rw [transpose_zero,map_zero,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    have hx := (mem_matricesInto _ _).mp (col i hi) ⟨x,rfl⟩
    exact zero.le hx
  change G.ncard ≤ 7
  rw [empty,Set.ncard_empty]
  decide

theorem zeros [Infinite K] : {i | A.z.val i = 0}.ncard ≤ 7 := by
  have sub : {i | A.z.val i = 0} ⊆ {i | middle a η i A.h = 0} :=
    fun i hi => pure_killed A.prep A.hn A.φ A.pn A.z A.eq i hi
  exact (Set.ncard_le_ncard sub).trans (A.few_inactive A.h A.hn)

theorem kills (p : V K) (hp : p ∈ coordinateHyperplane A.h.val) (u : V K) :
    realize a η A.z u *ᵥ p = 0 := by
  funext i
  have eq := table_read A.z u (Pi.single i 1)
  have hit := congrArg (fun h => h ⬝ᵥ p) eq
  rw [A.eq,← dotProduct_mulVec,single_dotProduct,one_mul] at hit
  change (A.φ (normalizedRead a η u (Pi.single i 1)) • A.h.val) ⬝ᵥ p = _ at hit
  rw [smul_dotProduct,show A.h.val ⬝ᵥ p = 0 from hp,smul_zero] at hit
  exact hit.symm

end Decomposable
end
end Length39
