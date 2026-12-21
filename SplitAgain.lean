module

public import PlaneFill

@[expose] public section

/-! Linear maps on an open family of incident planes glue as soon
as they agree on pairwise intersections. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem split_again (out : g ∉ Submodule.span K {f}) {z h : V K}
    (fz : f ⬝ᵥ z = 0) (gz : g ⬝ᵥ z = 0) (hz : h ⬝ᵥ z ≠ 0)
    {v : V K} (hv : h ⬝ᵥ v = 0) :
    ∃ u w, f ⬝ᵥ u = 0 ∧ g ⬝ᵥ w = 0 ∧ h ⬝ᵥ u = 0 ∧ h ⬝ᵥ w = 0 ∧ u+w=v := by
  obtain ⟨p,q,hp,hq,e⟩ := split_rows out v
  let c := (h ⬝ᵥ p)/(h ⬝ᵥ z)
  have proj : h ⬝ᵥ (c • z) = h ⬝ᵥ p := by
    unfold c
    rw [dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hz]
  refine ⟨p-c • z,q+c • z,?_,?_,?_,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_smul,fz,hp,smul_zero,sub_zero]
  · rw [dotProduct_add,dotProduct_smul,gz,hq,smul_zero,add_zero]
  · rw [dotProduct_sub,proj,sub_self]
  · rw [dotProduct_add,proj,← dotProduct_add,add_comm,e,hv]
  rw [← e]
  abel

omit [Fintype I] in
theorem choose_axis (rn : r ≠ 0) (fn : f ≠ 0) (gn : g ≠ 0) :
    ∃ z ∉ Submodule.span K {r}, f ⬝ᵥ z = 0 ∧ g ⬝ᵥ z = 0 := by
  have bad : ¬ coordinateHyperplane f ⊓ coordinateHyperplane g ≤ Submodule.span K {r} := by
    intro h
    have e := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane f) (coordinateHyperplane g)
    have cap := (coordinateHyperplane f ⊔ coordinateHyperplane g).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at cap
    have lim := Submodule.finrank_mono h
    rw [finrank_span_singleton rn] at lim
    have h1 := hyper_dim _ fn
    have h2 := hyper_dim _ gn
    omega
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp bad
  exact ⟨z,out,hz.1,hz.2⟩

omit [Fintype I] in
theorem change_center [Infinite K] (op : OpenLine K S)
    {h x z : V K} (hh : Here S r h) (hx : h ⬝ᵥ x = 0)
    (fr : f ⬝ᵥ r = 0) (fz : f ⬝ᵥ z = 0) (fx : f ⬝ᵥ x ≠ 0)
    (out : z ∉ Submodule.span K {r}) :
    ∃ k, Here S r k ∧ k ⬝ᵥ x = 0 ∧ k ⬝ᵥ z ≠ 0 := by
  by_cases ne : h ⬝ᵥ z ≠ 0
  · exact ⟨h,hh,hx,ne⟩
  have no : z ∉ Submodule.span K {r} ⊔ Submodule.span K {x} := by
    intro mem
    obtain ⟨p,hp,q,hq,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hp
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hq
    rw [← e,dotProduct_add,dotProduct_smul,dotProduct_smul,fr,smul_zero,zero_add] at fz
    have tn := (smul_eq_zero.mp fz).resolve_right fx
    exact out (Submodule.mem_span_singleton.mpr ⟨s,by rw [← e,tn,zero_smul,add_zero]⟩)
  obtain ⟨w,wn,orth⟩ := separate_row _ _ no
  have wr : w ⬝ᵥ r = 0 := (dotProduct_comm _ _).trans
    (orth _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))))
  have wx : w ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans
    (orth _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨t,tn,good⟩ := op.line _ hh.1 w
  refine ⟨_,⟨good,?_⟩,?_,?_⟩
  · rw [add_dotProduct,smul_dotProduct,wr,hh.2,smul_zero,zero_add]
  · rw [add_dotProduct,smul_dotProduct,wx,hx,smul_zero,zero_add]
  · rw [add_dotProduct,smul_dotProduct,not_not.mp ne,zero_add,dotProduct_comm w z]
    exact smul_ne_zero tn wn

end
end Five39
