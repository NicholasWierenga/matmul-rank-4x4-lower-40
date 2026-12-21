module

public import ColumnPlane

@[expose] public section

/-! For every row on the generic hyperplane there is an active
middle coefficient of restricted rank at least two. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

abbrev middle (a : Square K I) (η : V K) (i : I) :=
  (a.V i).vecMulLinear.domRestrict (coordinateHyperplane η)

namespace Anchor
variable (A : Anchor a η r S) [Infinite K]
include A

theorem few_inactive (hr : Fintype.card I = 38) (y : coordinateHyperplane η) (yn : y ≠ 0) :
    {i | middle a η i y = 0}.ncard ≤ 6 := by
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
    obtain ⟨f,hf,_⟩ := A.live
    obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center _ hf
    have mem : η ∈ L := eq.ge ((dotProduct_comm y.val η).trans (show η ⬝ᵥ y.val = 0 from y.property))
    have all : L = ⊤ := rd.av G mem
    have e := Submodule.finrank_mono sub
    rw [all,finrank_top,show finrank K (V K) = 4 by simp [V]] at e
    exact (by decide : ¬ (4 : ℕ) ≤ 3) (e.trans sz.le)
  have hn := A.win.prep.hn
  have nz : a.rotate.toCoefficients.NonzeroTerms := fun i =>
    ⟨(hn i).2.1,(hn i).2.2,(hn i).1⟩
  by_cases h : finrank K L = 2
  · exact Square39.plane_count a.rotate nz hr.le G L h col
  by_cases p : finrank K L = 1
  · exact (Square39.line_count a.rotate nz hr.le G L p col).trans (by decide)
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
  change G.ncard ≤ 6
  rw [empty,Set.ncard_empty]
  decide

theorem active_wide (hr : Fintype.card I = 38) (y : coordinateHyperplane η) (yn : y ≠ 0) :
    ∃ i, middle a η i y ≠ 0 ∧ 2 ≤ finrank K (middle a η i).range := by
  classical
  by_contra! all
  let G := {i | middle a η i y = 0}
  have top := A.few_inactive hr y yn
  have size : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim _ A.win.prep.hη
    omega
  have le : ∑ i, finrank K (rowImage a i (coordinateHyperplane η)) ≤
      ∑ i : I, (1 + if i ∈ G then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    rw [rowImage,← LinearMap.range_domRestrict]
    change finrank K (middle a η i).range ≤ _
    split
    · next h =>
      have pos := Submodule.one_le_finrank_iff.mpr
        ((middle a η i).ker.ne_bot_iff.mpr ⟨y,h,yn⟩)
      have b : finrank K (middle a η i).range + finrank K (middle a η i).ker = finrank K (coordinateHyperplane η) := LinearMap.finrank_range_add_finrank_ker (K:=K)
        (V:=coordinateHyperplane η) (V₂:=V K) (middle a η i)
      omega
    next h => exact Nat.le_of_lt_succ (all _ h)
  have lo := (crossed a _).trans le
  have cnt : (∑ i, if i ∈ G then 1 else (0 : ℕ)) = G.ncard := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (Set.ncard_coe_finset (Finset.univ.filter (fun i => i ∈ G))).symm.trans
      (congrArg Set.ncard (by ext;simp))
  rw [size,Finset.sum_add_distrib,cnt,Finset.sum_const,Finset.card_univ,hr,smul_eq_mul] at lo
  change G.ncard ≤ 6 at top
  omega

end Anchor
end
end Five39
