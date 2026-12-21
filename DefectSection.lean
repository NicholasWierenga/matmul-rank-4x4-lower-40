module

public import ThreeMaps

@[expose] public section

/-! The common defect admits a linear section on the full
four-dimensional space of centers. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

structure Common (a : Square K I) (η : V K) where
  q : QuotB a η
  nonzero : q ≠ 0
  σ : V K →ₗ[K] (I → K)
  law : ∀ f u, (B0 a η).mkQ (words a η u * σ f) = (f ⬝ᵥ u) • q

theorem Setting.section_of_one [Infinite K] (A : Setting a η S v)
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

namespace Common
variable (C : Common a η)

theorem incident (f : V K) : C.σ f ∈ atZ a η f := by
  rw [atZ_iff]
  intro u hu
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (B0 a η).mkQ (words a η u * C.σ f) = 0
  rw [C.law,hu,zero_smul]

theorem genuine (fn : f ≠ 0) : C.σ f ∉ fullZ a η := by
  intro h
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  have z : (B0 a η).mkQ (words a η u * C.σ f) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (mem_conductor.mp h _ (words_mem _ _ _))
  rw [C.law,dotProduct_comm,hu,one_smul] at z
  exact C.nonzero z

theorem full_plus (A : Setting a η S v) (hf : f ∈ S) :
    fullZ a η ⊔ Submodule.span K {C.σ f} = atZ a η f := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_le (to_atZ a η f) ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.incident _))
  rw [Submodule.finrank_sup_span_singleton (C.genuine (A.window.center f hf).1),A.core,A.window.dim _ hf]

end Common
end
end High39.Last
