module

public import NoFive344

@[expose] public section

/-! Restricting the dual span to the plane and reading at the common
kernel row leaves three parameters. One evaluation identifies this
space with the whole three-space. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}


def reading (H : Submodule K (Three K)) (b : V K) :
    Double K →ₗ[K] (H →ₗ[K] Three K) where
  toFun F := ((LinearMap.applyₗ b).comp F).domRestrict H
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

abbrev rows (a : Rect K I) (η : V K) (H : Submodule K (Three K)) (b : V K) :=
  (dualTest a η).range.map (reading H b)

variable (H : Submodule K (Three K)) (b : V K)
    (d : finrank K H = 2) (bn : b ≠ 0) (kill : ∀ v ∈ H, response a η v b = 0)
    [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η))

include hr n z kill in
theorem rows_size (four : finrank K (planeValues a η) = 4)
    (dim : finrank K (dualTest a η).range = 18) :
    finrank K (rows a η H b) ≤ 3 := by
  have small : (origin a η).map (reading H b) ≤ Submodule.span K {H.subtype} := by
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hF
    apply Submodule.mem_span_singleton.mpr
    refine ⟨s ⬝ᵥ b,LinearMap.ext (fun v => ?_)⟩
    change (s ⬝ᵥ b) • v.val = R (normalizedRead a η v.val b) + (s ⬝ᵥ b) • v.val
    rw [show normalizedRead a η v.val b = 0 from Subtype.ext (kill _ v.property),map_zero,zero_add]
  have cap := (Submodule.finrank_mono small).trans (finrank_span_le_card (R:=K) {H.subtype})
  simp only [Set.toFinset_singleton,Finset.card_singleton] at cap
  have sub : origin a η ≤ (dualTest a η).range := by
    apply sup_le probes_sub
    rintro _ ⟨s,rfl⟩
    exact diagonal_mem n.nonzero s
  have size := on_subspace (K:=K) (X:=Double K) (Y:=H →ₗ[K] Three K)
    (reading H b) (origin a η) (dualTest a η).range sub
  rw [origin_size hr n z,four,dim] at size
  unfold rows
  omega

include hr n z d in
theorem exists_surjective :
    ∃ r : H, r ≠ 0 ∧ (dualTest a η).range.map (ev r.val) = ⊤ := by
  obtain ⟨L,dL,avoid⟩ := nonsupport a η hr n z
  have r := Submodule.finrank_sup_add_finrank_inf_eq H L
  have hi := (H ⊔ L : Submodule K (Three K)).finrank_le
  rw [show finrank K (Three K) = 3 by simp [Three]] at hi
  have low : 1 ≤ finrank K (H ⊓ L : Submodule K (Three K)) := by omega
  obtain ⟨v,hv,vn⟩ := (H ⊓ L : Submodule K (Three K)).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp low)
  refine ⟨⟨v,hv.1⟩,fun e => vn (congrArg Subtype.val e),?_⟩
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have lo := eval_lower a η v
  rw [avoid v hv.2 vn,finrank_bot,add_zero] at lo
  rw [Module.finrank_linearMap,show finrank K (Three K) = 3 by simp [Three],
    show finrank K (V K) = 4 by simp [V]]
  exact lo

include hr n z d bn kill in
theorem bijective_rows (four : finrank K (planeValues a η) = 4)
    (dim : finrank K (dualTest a η).range = 18) :
    ∃ r : H, r ≠ 0 ∧ Function.Bijective
      ((LinearMap.applyₗ r).domRestrict (rows a η H b) : rows a η H b →ₗ[K] Three K) := by
  obtain ⟨r,rn,full⟩ := exists_surjective H d hr n z
  let F : rows a η H b →ₗ[K] Three K := (LinearMap.applyₗ r).domRestrict (rows a η H b)
  have onto : Function.Surjective F := by
    intro x
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one b bn
    have mem : (dotProductBilin K K v).smulRight x ∈
        (dualTest a η).range.map (ev r.val) := by rw [full];exact Submodule.mem_top
    obtain ⟨C,hC,he⟩ := mem
    refine ⟨⟨_,Submodule.mem_map_of_mem (f:=reading H b) hC⟩,?_⟩
    change C r.val b = x
    rw [show C r.val = _ from he,LinearMap.smulRight_apply,
      show dotProductBilin K K v b = 1 from hv,one_smul]
  have lo := LinearMap.finrank_le_finrank_of_surjective onto
  have hi := rows_size H b kill hr n z four dim
  have eq := le_antisymm (hi.trans_eq (show finrank K (Three K) = 3 by simp [Three]).symm) lo
  exact ⟨r,rn,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K:=K) (V:=rows a η H b) (V₂:=Three K) (f:=F) eq).mpr onto,onto⟩

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.bijective_rows

