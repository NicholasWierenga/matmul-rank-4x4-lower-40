module

public import FourFamily

@[expose] public section

/-! On the variable seven branch, the four-dimensional family
of defect lifts and the projected upper bound coexist. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

theorem section_of_one [Infinite K] (A : Jump a η S n v)
    (one : finrank K (defects a η S v) = 1) : Nonempty (Common a η) := by
  let Q := globalDefect a η
  obtain ⟨q,hq,qn⟩ := (defects a η S v).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp A.positive)
  have get (f : V K) (hf : f ∈ S) : tensor f q ∈ Q.range := by
    have le : values Q v f ≤ defects a η S v := in_values hf
    have eq := Submodule.eq_of_le_of_finrank_le le (one.le.trans_eq (A.band.values_dim _ hf).symm)
    obtain ⟨z,hz,e⟩ := eq.ge hq
    refine ⟨(f ⬝ᵥ v) • z,?_⟩
    apply LinearMap.ext
    intro u
    change Q ((f ⬝ᵥ v) • z) u = (f ⬝ᵥ u) • q
    rw [← show Q z v = q from e,map_smul,LinearMap.smul_apply,
      fibre_value Q f z hz v (A.good f hf) u,smul_smul,mul_div_cancel₀ _ (A.good f hf)]
  have all (g : V K) : tensor g q ∈ Q.range := by
    obtain ⟨f,hf⟩ := A.window.live
    obtain ⟨t,tn,ht⟩ := A.window.line.line f hf g
    have h := get _ ht
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at h
    exact (Submodule.smul_mem_iff _ tn).mp ((Submodule.add_mem_iff_right _ (get f hf)).mp h)
  obtain ⟨L,hL⟩ := partial_inverse Q
  refine ⟨⟨q,qn,L.comp (tensor.flip q),?_⟩⟩
  intro f u
  exact DFunLike.congr_fun (hL _ (all f)) u


theorem start [IsAlgClosed K] (A : Data a η S 7) (six : finrank K (fullZ a η) = 6) :
    ∃ T v, Family a η T 7 v ∧ Nonempty (Common a η) := by
  obtain ⟨U,v,J⟩ := make_jump A.win (by omega)
  have one := J.constant_seven A.size rfl A.triples
  obtain ⟨T,op,ne,le,cap⟩ := Projected.open_four J.window A.size six.le
  exact ⟨T,v,⟨⟨shrink J.window op ne le,J.core,fun g hg => J.good _ (le hg)⟩,
    A.size,by decide,cap⟩,section_of_one J one⟩

end
end Length39.Section
