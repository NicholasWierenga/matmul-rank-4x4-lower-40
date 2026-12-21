module

public import RowRestrict344
public import MMRank.RankOneHyperplanes

@[expose] public section

/-! A basis consisting of label values yields three simple tests.
Each test vanishes off the labels missed by one direction in H. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}


variable (a : Rect K I) (η : V K) (H : Submodule K (Three K)) (b : V K)

def entry (i : I) : rows a η H b :=
  ⟨reading H b (dualTest a η (Pi.single i 1)),
    ⟨_,⟨_,rfl⟩,rfl⟩⟩

theorem entry_value (i : I) (v : H) :
    (entry a η H b i).val v = labelForm a η i v.val • output a i b :=
  generator _ _ _ _ _

abbrev takeRow (v : H) : rows a η H b →ₗ[K] Three K :=
  (LinearMap.applyₗ v).domRestrict (rows a η H b)

variable (r : H) (bij : Function.Bijective (takeRow a η H b r))
include bij

theorem label_basis :
    ∃ E : Basis (Fin 3) K (Three K),
      ∀ j, ∃ i, E j = (entry a η H b i).val r := by
  let S := Set.range (fun i => (entry a η H b i).val r)
  have full : Submodule.span K S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨_,⟨_,⟨w,rfl⟩,rfl⟩⟩,rfl⟩ := bij.2 x
    change (reading H b (dualTest a η w)) r ∈ _
    have eq : w = ∑ i, w i • Pi.single i 1 := by
      funext i
      simp [Pi.single_apply]
    rw [eq,map_sum,map_sum,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,map_smul,LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  obtain ⟨E,hE⟩ := exists_basis_in_spanning_set (Pi.basisFun K (Fin 3)) S full
  exact ⟨E,fun j => (hE j).elim (fun i hi => ⟨i,hi.symm⟩)⟩

theorem entry_determined (E : Basis (Fin 3) K (Three K))
    (pick : Fin 3 → I) (hE : ∀ j, E j = (entry a η H b (pick j)).val r)
    (j : Fin 3) (v : H) (zero : labelForm a η (pick j) v.val = 0) :
    ∀ i, E.coord j ((entry a η H b i).val v) = 0 := by
  let L := LinearEquiv.ofBijective (takeRow a η H b r) bij
  let p := (E.coord j).comp ((takeRow a η H b v).comp L.symm.toLinearMap)
  have z : p = 0 := by
    apply E.ext
    intro k
    have e : L.symm (E k) = entry a η H b (pick k) :=
      L.symm_apply_eq.mpr (hE k)
    change E.coord j (takeRow a η H b v (L.symm (E k))) = 0
    rw [e]
    change E.coord j ((entry a η H b (pick k)).val v) = 0
    rw [entry_value,map_smul,smul_eq_mul]
    by_cases h : k = j
    · subst k;rw [zero,zero_mul]
    have ne : labelForm a η (pick k) r.val ≠ 0 := by
      intro ht
      exact E.ne_zero k (by rw [hE,entry_value,ht,zero_smul])
    have van : E.coord j (E k) = 0 := by simp [h]
    rw [hE,entry_value,map_smul,smul_eq_mul] at van
    rw [(mul_eq_zero.mp van).resolve_left ne,mul_zero]
  intro i
  have h := DFunLike.congr_fun z (L (entry a η H b i))
  change E.coord j (takeRow a η H b v (L.symm (L (entry a η H b i)))) = 0 at h
  rw [L.symm_apply_apply] at h
  exact h

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.label_basis
#print axioms Rect33.Eighteen.entry_determined

