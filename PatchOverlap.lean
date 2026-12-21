module

public import OpenPatch

@[expose] public section

/-! Select an open subfamily meeting two specified charts
along good directions. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

namespace Anchor
variable (A : Anchor a η r S) [Infinite K]
include A

omit [Infinite K] in
theorem shrink (T : Set (V K)) (op : OpenLine K T) (sub : T ⊆ S)
    (ne : ∃ f ∈ T, f ⬝ᵥ r = 0) : Anchor a η r T :=
  ⟨⟨A.win.prep,op,⟨_,ne.choose_spec.1⟩,fun _ hf => A.win.center _ (sub hf),
    fun _ hf => A.win.dim _ (sub hf)⟩,A.rn,A.unit,A.cap,A.low,ne,
    fun f h => A.locate f (sub h)⟩

theorem common_patch (op : OpenLine K U) (hz : z ∈ U) (zo : z ∉ Submodule.span K {r})
    (hf : Here S r f) (hg : Here S r g) (fz : f ⬝ᵥ z = 0) (gz : g ⬝ᵥ z = 0)
    (out : g ∉ Submodule.span K {f}) :
    ∃ T, Anchor a η r T ∧ T ⊆ S ∧ ∀ k ∈ T, k ⬝ᵥ z ≠ 0 ∧
      (∃ x ∈ U, k ⬝ᵥ x = 0 ∧ f ⬝ᵥ x = 0) ∧ (∃ x ∈ U, k ⬝ᵥ x = 0 ∧ g ⬝ᵥ x = 0) := by
  obtain ⟨t,tn,good⟩ := A.win.line.line _ hf.1 g
  let h := f+t • g
  have hr : h ⬝ᵥ r = 0 := by unfold h;rw [add_dotProduct,smul_dotProduct,hf.2,hg.2,smul_zero,zero_add]
  have hy : z ⬝ᵥ h = 0 := by
    unfold h
    rw [dotProduct_comm,add_dotProduct,smul_dotProduct,fz,gz,smul_zero,zero_add]
  have left : h ∉ Submodule.span K {f} := by
    intro hm
    have f0 : f ∈ Submodule.span K {f} := Submodule.subset_span (Set.mem_singleton _)
    exact out ((Submodule.smul_mem_iff _ tn).mp ((Submodule.add_mem_iff_right _ f0).mp hm))
  have right : h ∉ Submodule.span K {g} := by
    intro hm
    have g0 : g ∈ Submodule.span K {g} := Submodule.subset_span (Set.mem_singleton _)
    have mem := (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ t g0)).mp hm
    have sub := (Submodule.span_singleton_le_iff_mem _ _).mpr mem
    have eq := Submodule.eq_of_le_of_finrank_le sub (by
      rw [finrank_span_singleton (A.win.center _ hf.1).1,
        finrank_span_singleton (A.win.center _ hg.1).1])
    exact out (eq.ge g0)
  obtain ⟨p,hp,pf⟩ := unit_separate _ _ left
  obtain ⟨q,hq,qg⟩ := unit_separate _ _ right
  let W := S ∩ (along z p ⁻¹' U) ∩ (along z q ⁻¹' U)
  have line : OpenLine K W := (A.win.line.inter (op.preimage _)).inter (op.preimage _)
  have hw : h ∈ W := by
    refine ⟨⟨good,?_⟩,?_⟩
    · change along z p h ∈ U
      rwa [along_fix hy hp]
    change along z q h ∈ U
    rwa [along_fix hy hq]
  let T := W ∩ {k | k ∉ coordinateHyperplane z}
  have sub : T ⊆ S := fun _ hx => hx.1.1.1
  obtain ⟨x,xz,xr⟩ := unit_separate _ _ zo
  obtain ⟨b,bn,bh⟩ := line.line h hw x
  have kt : h+b • x ∈ T := by
    refine ⟨bh,?_⟩
    change z ⬝ᵥ (h+b • x) ≠ 0
    rw [dotProduct_comm,add_dotProduct,smul_dotProduct,(dotProduct_comm h z).trans hy,xz,
      smul_eq_mul,mul_one,zero_add]
    exact bn
  have kr : (h+b • x) ⬝ᵥ r = 0 := by
    rw [add_dotProduct,smul_dotProduct,hr,xr,smul_zero,zero_add]
  refine ⟨T,A.shrink _ (line.inter (outside_open _)) sub ⟨_,kt,kr⟩,sub,?_⟩
  intro k hk
  exact ⟨fun e => hk.2 ((dotProduct_comm z k).trans e),
    ⟨_,hk.1.1.2,along_orth _ _ _,along_in fz ((dotProduct_comm _ _).trans pf) _⟩,
    ⟨_,hk.1.2,along_orth _ _ _,along_in gz ((dotProduct_comm _ _).trans qg) _⟩⟩

end Anchor
end
end Five39
