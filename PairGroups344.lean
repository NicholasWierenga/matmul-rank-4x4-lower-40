module

public import Triad344
public import PairLift344

@[expose] public section

/-! Distinct test supports meet only where the whole plane vanishes.
Each support has at most one second coefficient after deleting b. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

variable {H : Submodule K (Three K)} {b : V K} {E : Basis3 K} (D : Triad a η H b E)

abbrev test (E : Basis3 K) (b : V K) (j : Fin 3) := vecMulVec (axis E j) b

theorem test_at (E : Basis3 K) (b : V K) (j k : Fin 3) :
    E k ᵥ* test E b j = if k = j then b else 0 := by
  rw [test,vecMul_vecMulVec,axis_test]
  split <;> simp

theorem test_mem_group (j : Fin 3) :
    test E b j ∈ a.toCoefficients.supportedTests (group a E b j) :=
  (Coefficients.mem_supportedTests _ _ _).mpr (fun _ h => not_not.mp h)

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)

include D
omit [IsAlgClosed K] in
theorem group_count (hr : Fintype.card I = 32) (n : Normal a η) (j : Fin 3) :
    6 ≤ (group a E b j).ncard := six_simple a η hr n _ _ (axis_nonzero E j) D.bn

include hr n z safe

theorem overlap_dark (j k : Fin 3) (ne : j ≠ k) :
    group a E b j ∩ group a E b k ⊆ dark a η H := by
  intro i hi
  have h₁ : labelForm a η i (D.v j) = 0 := (label_eval _ _ _ _).trans (D.miss _ _ hi.1)
  have h₂ : labelForm a η i (D.v k) = 0 := (label_eval _ _ _ _).trans (D.miss _ _ hi.2)
  intro v hv
  by_contra bad
  let L := (labelForm a η i).domRestrict H
  have non : L ≠ 0 := fun eq => bad ((label_eval _ _ _ _).symm.trans
    (DFunLike.congr_fun eq ⟨v,hv⟩))
  have size := Five.hyperplane_dim L non
  rw [D.dh] at size
  let y : H := ⟨D.v k,D.hv k⟩
  have yn : y ≠ 0 := fun e => D.vn k (congrArg Subtype.val e)
  have eq : Submodule.span K {y} = L.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr h₂)
    rw [finrank_span_singleton yn]
    omega
  have full : (⟨D.v j,D.hv j⟩ : H) ∈ Submodule.span K {y} := by
    rw [eq]
    exact LinearMap.mem_ker.mpr h₁
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp full
  have pt : D.v j = t • D.v k := congrArg Subtype.val ht.symm
  let J := missing a η (D.v j)
  have incl (r : Fin 3) (h : ∀ i ∈ group a E b r, rectWord a η (D.v j) i = 0) :
      test E b r ∈ a.toCoefficients.supportedTests J := by
    rw [Coefficients.mem_supportedTests]
    intro i hi
    exact by_contra (fun hn => hi (h i hn))
  have mem := incl j (D.miss j)
  have mem' := incl k (by
    intro i hi
    rw [pt,map_smul,Pi.smul_apply,D.miss k i hi,smul_zero])
  have tn : test E b j ≠ 0 := fun e =>
    ((outerProduct_eq_zero_iff _ _).mp e).elim (axis_nonzero E j) D.bn
  have single : Submodule.span K {test E b j} = a.toCoefficients.supportedTests J := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
    rw [finrank_span_singleton tn]
    exact one_off a η hr n z safe _ (D.vn j) J (fun _ h => h)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (single.ge mem')
  have val := congrArg (fun C : Left (K:=K) => E k ᵥ* C) hc
  change E k ᵥ* (c • test E b j) = E k ᵥ* test E b k at val
  rw [vecMul_smul,test_at,test_at,ite_eq_right ne.symm,smul_zero,ite_eq_left rfl] at val
  exact D.bn val.symm

theorem group_rank (j : Fin 3) :
    finrank K (projectBeta a (group a E b j) (includeRow (Submodule.span K {b}))).range ≤ 1 := by
  let G := group a E b j
  let R := a.toCoefficients.supportedTestImage G
  have mem : b ∈ R := by
    apply le_iSup (fun C : a.toCoefficients.supportedTests G => C.val.vecMulLinear.range)
      ⟨test E b j,test_mem_group j⟩
    exact ⟨E j,by change E j ᵥ* test E b j = b;rw [test_at,ite_eq_left rfl]⟩
  have sub : R ≤ (response a η (D.v j)).ker := off_rows a η _ G (D.miss j)
  have cap : finrank K R ≤ 1 := by
    apply (Submodule.finrank_mono sub).trans
    rw [response_kernel]
    have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
    exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
      (show finrank K (V K) = 4 by simp [V]) hf z _ (D.vn j)
  have eq : Submodule.span K {b} = R := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr mem) (cap.trans_eq (finrank_span_singleton D.bn).symm)
  have d : finrank K R = 1 := by rw [← eq,finrank_span_singleton D.bn]
  have hi := projected_cap a η _ G (D.miss j) d n (D.vn j) (high_zero hr n z).2
  rw [pair_preserved _ _ (safe G) n.nonzero hi] at hi
  rw [eq]
  exact hi

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.overlap_dark
#print axioms Rect33.Eighteen.group_rank

