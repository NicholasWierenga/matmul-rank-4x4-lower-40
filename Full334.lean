module

public import Second334

@[expose] public section

/-! Saturation of the column-family bound would put every compatible
column map tensored with every row of the hyperplane back in the
second conductor. This forces vanishing after evaluation on each
individual multiplier kernel. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

def word : P K →ₗ[K] (I → K) := a.toCoefficients.alpha.comp (vecMulVecBilin K K η)

abbrev label (i : I) : P K →ₗ[K] K := (LinearMap.proj i).comp (word a η)

theorem word_one (n : Normal a η) : ∃ u, word a η u = 1 := by
  obtain ⟨A,hA,ha⟩ := n.one
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η n.nonzero ⟨A,hA⟩
  exact ⟨u,(congrArg a.toCoefficients.alpha (congrArg Subtype.val hu)).trans ha⟩

theorem label_kernel (i : I) : 2 ≤ finrank K (label a η i).ker := by
  have d := (label a η i).finrank_range_add_finrank_ker
  have e := (label a η i).range.finrank_le
  rw [Module.finrank_self] at e
  rw [show finrank K (P K) = 3 by simp [P]] at d
  omega

theorem orthogonal_span (hη : η ≠ 0) :
    coordinateOrthogonal (coordinateHyperplane η) = Submodule.span K {η} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    intro x hx
    exact (dotProduct_comm x η).trans (show η ⬝ᵥ x = 0 from hx)
  · rw [finrank_coordinateOrthogonal,dimF η hη,finrank_span_singleton hη,Fintype.card_fin]

theorem line_value (n : Normal a η) (full : (family a η n).range = ambient a η)
    (D : Col K) (hd : D ∈ compatible a η) (i : I) (u : P K) (hu : word a η u i = 0) :
    a.V i *ᵥ D u ∈ Submodule.span K {η} := by
  rw [← orthogonal_span η n.nonzero]
  intro g hg
  obtain ⟨z,hz⟩ := second_pure a η n full D hd g hg
  have he := congrFun (second_beta a η z u) i
  rw [hz u] at he
  change trace (a.V i * vecMulVec (D u) g) = word a η u i * z.val i at he
  rw [mul_vecMulVec,trace_vecMulVec,hu,zero_mul] at he
  exact (dotProduct_comm _ _).trans he

section
variable [IsAlgClosed K] (w : Window a η) (he : finrank K (E a η) = 6)
    (hz : finrank K (Z a η) = 4)
include w he hz

theorem no_full_label (i : I) : η ∉ (a.V i).mulVecLin.range := by
  intro hi
  let L := Submodule.span K {η}
  let q := L.mkQ.comp (a.V i).mulVecLin
  have sur : Function.Surjective q := L.mkQ_surjective.comp (w.regular i hi)
  have dq : finrank K q.ker = 2 := by
    have d := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,Submodule.finrank_quotient,
      show finrank K L = 1 from finrank_span_singleton w.nonzero,
      show finrank K (Fin 3 → K) = 3 by simp,show finrank K (Fin 4 → K) = 4 by simp] at d
    change 2 + finrank K q.ker = 4 at d
    omega
  let W := (label a η i).ker
  have dw := label_kernel a η i
  let _ : AddCommGroup (compatible a η) :=
    Submodule.addCommGroup (R := K) (M := Col K) _
  let _ : Nontrivial W := finrank_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) dw)
  let _ : Nontrivial (compatible a η) := finrank_pos_iff.mp (by
    rw [compatible_two a η w he (by omega)];decide)
  have mem (D : compatible a η) (u : W) : D.val u.val ∈ q.ker :=
    (Submodule.Quotient.mk_eq_zero L).mpr
      (line_value a η w.toNormal (family_full a η w he hz) _ D.property i _ u.property)
  let B : compatible a η →ₗ[K] W →ₗ[K] q.ker :=
    { toFun D := (D.val.domRestrict W).codRestrict _ (mem D)
      map_add' := by intros; apply LinearMap.ext; intro; apply Subtype.ext; rfl
      map_smul' := by intros; apply LinearMap.ext; intro; apply Subtype.ext; rfl }
  have bn : ∀ D u, B D u = 0 → D = 0 ∨ u = 0 := by
    intro D u h
    by_cases de : D.val = 0
    · exact Or.inl (Subtype.ext de)
    have inj := compatible_injective a η w he _ D.property de
    have e : D.val u.val = 0 := congrArg Subtype.val h
    exact Or.inr (Subtype.ext (inj (e.trans (map_zero _).symm)))
  have dc := compatible_two a η w he (by omega)
  have le := finrank_right_le_one_of_nonsingular_bilinear (dc.trans dq.symm) B bn
  exact (by decide : ¬ 2 ≤ 1) (dw.trans le)

theorem label_zero (D : Col K) (hd : D ∈ compatible a η) (i : I) (u : P K)
    (hu : word a η u i = 0) : a.V i *ᵥ D u = 0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (line_value a η w.toNormal (family_full a η w he hz) D hd i u hu)
  by_cases z : c = 0
  · rw [← hc,z,zero_smul]
  exact (no_full_label a η w he hz i ((Submodule.smul_mem_iff _ z).mp
    (by rw [hc]; exact ⟨D u,rfl⟩))).elim

end

end
end Rank334

#print axioms Rank334.label_zero
