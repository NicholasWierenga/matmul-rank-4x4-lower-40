module

public import SixRatios39

@[expose] public section

/-! A fixed four-dimensional extension exists. If the ratio
corrections all vanish modulo the full three-space, the surviving
words contradict the one-dimensional extension bound. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

theorem fixed_of_six [IsAlgClosed K] (A : Family a η S 6 v) (C : Common a η) :
    FixedSix a η v := by
  have lo := A.lower_three
  have hi := A.full_six
  by_cases d : finrank K (fullMaps a η) = 4
  · obtain ⟨T,U,h⟩ := A.saturate le_rfl d (fun f _ => mapped_full a η f)
    exact ⟨_,T,U,fun f hf => (h f hf).ge,le_rfl,d⟩
  have three : finrank K (fullMaps a η) = 3 := by omega
  by_contra nf
  obtain ⟨y,out,fx⟩ := corrections_six C A three nf
  obtain ⟨b₀,c₀,good⟩ := choose_columns A.window.prep.hη out
  obtain ⟨α,s,hb₀⟩ := fx b₀
  obtain ⟨β,t,hc₀⟩ := fx c₀
  let b := b₀ - α • y
  let c := c₀ - β • y
  have hb : C.Corrected b s := hb₀
  have hc : C.Corrected c t := hc₀
  have sep : Separating η y b c := good α β
  obtain ⟨N,dn,all⟩ := C.three_words A.setting three b s c t hb hc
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
  have bad : finrank K H ≤ 2 := short_two M E A.toJump.dm A.window.prep.h1 tiny
    (show finrank K E ≤ finrank K H + 2 by omega)
  omega


theorem fixed_six_setup [IsAlgClosed K] (A : Data a η S 6) (five : finrank K (fullZ a η) = 5) :
    ∃ v, FixedSix a η v ∧ Nonempty (Common a η) := by
  obtain ⟨T,v,h,C⟩ := start_six A five
  exact ⟨v,fixed_of_six h C.some,C⟩

end
end Length39.Section
#print axioms Length39.Section.fixed_of_six
#print axioms Length39.Section.fixed_six_setup
