module

public import ProductBox
public import ShortTwo

@[expose] public section

/-! The three surviving words contradict the two-dimensional
conductor bound, closing the last numerical case. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}


theorem Common.impossible [IsAlgClosed K] (C : Common a η) (A : Setting a η S v)
    (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1) : False := by
  obtain ⟨y,b,s,c,t,sep,hb,hc⟩ := C.chosen A hr one
  obtain ⟨N,dn,all⟩ := C.three_words A (A.three hr one) b s c t hb hc
  let M := Rank344.M a η
  let L := extensionBy a η (Submodule.span K {C.q})
  let E := C.box b s c t
  let H := conductor E M
  have inside : N ≤ H := by
    intro z hz
    obtain ⟨f,quot,e₁,e₂⟩ := all z hz
    apply mem_conductor.mpr
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η A.window.prep.hη ⟨B,hB⟩
    rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
    change signal a η b c (words a η u * z) ∈ Submodule.span K {(C.q,s,t)}
    apply Submodule.mem_span_singleton.mpr
    refine ⟨f ⬝ᵥ u,?_⟩
    exact Prod.ext (quot u).symm (Prod.ext (DFunLike.congr_fun e₁ u).symm
      (DFunLike.congr_fun e₂ u).symm)
  have base : B0 a η ≤ L := by
    intro z hz
    change (B0 a η).mkQ z ∈ Submodule.span K {C.q}
    rw [show (B0 a η).mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
    exact Submodule.zero_mem _
  have near : finrank K L ≤ 13 := (extend_upper A.window.prep.hη _).trans
    (by rw [finrank_span_singleton C.nonzero])
  have tiny : VeryShort M E :=
    short_from_base E A.window.prep L base (C.box_le b s c t) near
  have low : 3 ≤ finrank K H := dn.trans (Submodule.finrank_mono inside)
  have high : finrank K E ≤ 5 := C.box_small s t sep
  have bad : finrank K H ≤ 2 := short_two M E A.dm A.window.prep.h1 tiny
    (show finrank K E ≤ finrank K H + 2 by omega)
  omega

end
end High39.Last

namespace Rank39
open MMRank Projection44 High39.Last
variable {K I : Type*} [Field K] [Fintype I]

theorem exclude38 [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) : False := by
  obtain ⟨b,θ,T,v,_,_,_,A,one⟩ := one_value a hn hr
  obtain ⟨C⟩ := A.section_of_one one
  exact C.impossible A hr one

end Rank39
#print axioms Rank39.exclude38
