module

public import LiftColumns
public import NoFourth

@[expose] public section

/-! The five full words and the four lifted directions form
a nine-dimensional space. A corrected column in the three-space
of full maps gives a constraint of rank at most three. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

namespace Common
variable (C : Common a η)

abbrev Domain (a : Square K I) (η : V K) := fullZ a η × V K

def merge : Domain a η →ₗ[K] (I → K) := (fullZ a η).subtype.coprod C.σ

theorem merge_inj : Function.Injective C.merge := by
  apply (injective_iff_map_eq_zero C.merge).mpr
  rintro ⟨z,f⟩ e
  change z.val + C.σ f = 0 at e
  have eq : f = 0 := by
    by_contra fn
    apply C.genuine fn
    rw [eq_neg_of_add_eq_zero_right e]
    exact Submodule.neg_mem _ z.property
  subst f
  rw [map_zero,add_zero] at e
  exact Prod.ext (Subtype.ext e) rfl

theorem merge_law (w : Domain a η) (u : V K) :
    (B0 a η).mkQ (words a η u * C.merge w) = (w.2 ⬝ᵥ u) • C.q := by
  change (B0 a η).mkQ (words a η u * (w.1.val + C.σ w.2)) = _
  have z : (B0 a η).mkQ (words a η u * w.1.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (mem_conductor.mp w.1.property _ (words_mem _ _ u))
  rw [mul_add,map_add,z,zero_add,C.law]

def adjusted (b s : V K) : Domain a η →ₗ[K] Maps K :=
  ((columns a η).flip b).comp C.merge - (tensor.flip s).comp (LinearMap.snd K _ _)

def Corrected (b s : V K) : Prop := ∀ f, C.read b f - tensor f s ∈ fullMaps a η

theorem adjusted_in (b s : V K) (corr : C.Corrected b s) (w : Domain a η) :
    C.adjusted b s w ∈ fullMaps a η := by
  change columns a η (w.1.val + C.σ w.2) b - tensor w.2 s ∈ _
  rw [map_add,LinearMap.add_apply,add_sub_assoc]
  exact Submodule.add_mem _ (full_in w.1.property b) (corr w.2)

theorem three_words (A : Setting a η S v) (d : finrank K (fullMaps a η) = 3)
    (b s c t : V K) (corr : C.Corrected b s) (corr' : C.Corrected c t) :
    ∃ N : Submodule K (I → K), 3 ≤ finrank K N ∧
      ∀ z ∈ N, ∃ f, (∀ u, (B0 a η).mkQ (words a η u * z) = (f ⬝ᵥ u) • C.q) ∧
        column a η z b = tensor f s ∧ column a η z c = tensor f t := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let U := (C.adjusted b s).codRestrict D (C.adjusted_in b s corr)
  let W := (C.adjusted c t).codRestrict D (C.adjusted_in c t corr')
  let T := U.prod W
  refine ⟨T.ker.map C.merge,?_,?_⟩
  · have e := T.finrank_range_add_finrank_ker
    have hi := T.range.finrank_le
    have dim : finrank K (D × D) = 6 := by rw [Module.finrank_prod,d]
    have dom : finrank K (Domain a η) = 9 := by
      unfold Domain
      rw [Module.finrank_prod,A.core,show finrank K (V K) = 4 by simp [V]]
    have sz := (Submodule.equivMapOfInjective _ C.merge_inj T.ker).finrank_eq
    rw [dim] at hi
    rw [dom] at e
    rw [← sz]
    omega
  rintro _ ⟨w,hw,rfl⟩
  have z := LinearMap.mem_ker.mp hw
  have z₁ : C.adjusted b s w = 0 := congrArg Subtype.val (congrArg Prod.fst z)
  have z₂ : C.adjusted c t w = 0 := congrArg Subtype.val (congrArg Prod.snd z)
  exact ⟨w.2,C.merge_law w,sub_eq_zero.mp z₁,sub_eq_zero.mp z₂⟩

end Common
end
end High39.Last
#print axioms High39.Last.Setting.no_extra_line
#print axioms High39.Last.Common.three_words
