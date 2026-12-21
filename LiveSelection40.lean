module

public import DistinctPair40

@[expose] public section

/-! Select an injective evaluation pencil with one live direction and a second direction orthogonal to the tested center. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section Length39.Projected
variable {D : Submodule K (Maps K)} {e : V K}

omit [Fintype I] in
theorem alone {x y z : V K} (out : z ∉ Submodule.span K {x})
    (bad : y ∉ (Submodule.span K {x} ⊔ Submodule.span K {z} : Submodule K (V K))) :
    z ∉ (Submodule.span K {x} ⊔ Submodule.span K {y} : Submodule K (V K)) := by
  intro mem
  let H := Submodule.span K {x} ⊔ Submodule.span K {z}
  let T := Submodule.span K {x} ⊔ Submodule.span K {y}
  have sub : H ≤ T := sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
  have yout : y ∉ Submodule.span K {x} := fun h => bad (Submodule.mem_sup_left h)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    unfold T H
    rw [Submodule.finrank_sup_span_singleton yout,Submodule.finrank_sup_span_singleton out])
  exact bad (eq.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

namespace FixedJump
variable [Infinite K] (A : FixedJump a η S v D)
include A

theorem basis (hf : f ∈ S) (hg : g ∈ S)
    (diff : valueAt a η v f ≠ valueAt a η v g) (rn : r ≠ 0)
    (rf : f ⬝ᵥ r = 0) (rg : g ⬝ᵥ r = 0) :
    ∃ p q : V K, p ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧ g ⬝ᵥ p = 0 ∧ g ⬝ᵥ q ≠ 0 ∧
      Live a η q ∧ p ∉ Submodule.span K {r} ∧
      ∀ x y : K, x ≠ 0 ∨ y ≠ 0 → Function.Injective (evalAt D (x • p + y • q)) := by
  classical
  obtain ⟨e,he,ne,er,avoid⟩ := A.second hf hg diff rn
  have fn := (A.jump.window.center f hf).1
  let U := Submodule.span K {f} ⊔ Submodule.span K {e}
  have ef : e ∉ Submodule.span K {f} := by
    rintro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact er (by rw [smul_dotProduct,rf,smul_zero])
  have gf : g ∉ Submodule.span K {f} := by
    apply Band.outside (Q:=globalDefect a η) (v:=v)
    intro h
    exact diff (Submodule.eq_of_le_of_finrank_le h
      ((A.jump.band.values_dim _ hf).le.trans_eq (A.jump.band.values_dim _ hg).symm)).symm
  have gu : g ∉ U := by
    apply alone gf
    rintro m
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact er (by rw [add_dotProduct,smul_dotProduct,smul_dotProduct,rf,rg,smul_zero,smul_zero,zero_add])
  have point (i : I) : pts a η i ∉ U := by
    have out : pts a η i ∉ Submodule.span K {f} := by
      intro h
      have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
        (by rw [finrank_span_singleton fn,finrank_span_singleton (pts_nonzero A.jump.window.prep i)])
      exact A.generic f hf i i (Submodule.mem_sup_left (eq.ge (Submodule.mem_span_singleton_self _)))
    apply alone out
    intro h
    apply avoid i i
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    rw [add_comm]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup_left hy,_,hx,rfl⟩
  let E := commonRows f e
  let L (j : Option I) : Submodule K E :=
    (coordinateHyperplane (j.elim g (pts a η))).comap E.subtype
  have proper (j : Option I) : L j ≠ ⊤ := by
    have out : j.elim g (pts a η) ∉ U := by cases j with
      | none => exact gu
      | some i => exact point i
    obtain ⟨x,hx,ex⟩ := separate_row _ _ out
    let y : E := ⟨x,ex _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
      ex _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
    intro h
    exact hx ((show y ∈ (L j) by rw [h];trivial))
  obtain ⟨q,hq⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L proper
  have gq : g ⬝ᵥ q.val ≠ 0 := hq none
  have live : Live a η q.val := fun i h =>
    hq (some i) ((dotProduct_comm (pts a η i) q.val).trans ((words_apply _ _ _ _).symm.trans h))
  let Z := U ⊔ Submodule.span K {g}
  have properZ : Z ≠ ⊤ := by
    intro h
    have d : finrank K Z = 4 := by rw [h,finrank_top];simp [V]
    unfold Z at d
    rw [Submodule.finrank_sup_span_singleton gu] at d
    unfold U at d
    rw [Submodule.finrank_sup_span_singleton ef,finrank_span_singleton fn] at d
    contradiction
  obtain ⟨b,_,out⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr properZ)
  obtain ⟨p,bp,kp⟩ := separate_row Z b out
  have pn : p ≠ 0 := fun h => bp (by rw [h,dotProduct_zero])
  have pf : f ⬝ᵥ p = 0 := kp _ (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self _)))
  have pe : e ⬝ᵥ p = 0 := kp _ (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self _)))
  have pg : g ⬝ᵥ p = 0 := kp _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have pr : p ∉ Submodule.span K {r} := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [dotProduct_smul,smul_eq_mul] at pe
    exact pn (by rw [(mul_eq_zero.mp pe).resolve_right er,zero_smul])
  refine ⟨p,q.val,pn,pf,q.property.1,pg,gq,live,pr,?_⟩
  intro x y nz
  apply A.regular_pair hf he ne avoid
  · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,pf,show f ⬝ᵥ q.val = 0 from q.property.1,
      smul_zero,smul_zero,zero_add]
  · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,pe,show e ⬝ᵥ q.val = 0 from q.property.2,
      smul_zero,smul_zero,zero_add]
  intro h
  have z := congrArg (fun w : V K => g ⬝ᵥ w) h
  change g ⬝ᵥ (x • p + y • q.val) = g ⬝ᵥ (0 : V K) at z
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,pg,smul_zero,zero_add,dotProduct_zero,
    smul_eq_mul] at z
  have yz := (mul_eq_zero.mp z).resolve_right gq
  rw [yz,zero_smul,add_zero] at h
  exact nz.elim (fun xn => xn ((smul_eq_zero.mp h).resolve_right pn)) (fun yn => yn yz)

end FixedJump

end
end Length39.Four
