module

public import SevenRatios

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

theorem three_words (C : Common a η) (A : Family a η S 7 v) (d : finrank K (fullMaps a η) = 3)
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
    have dom : finrank K (Common.Domain a η) = 10 := by
      unfold Common.Domain
      rw [Module.finrank_prod,show finrank K (fullZ a η) = 6 from Nat.add_right_cancel A.core,show finrank K (V K) = 4 by simp [V]]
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


theorem fixed_of_seven [IsAlgClosed K] (A : Family a η S 7 v) (C : Common a η) :
    Fixed a η v := by
  have lo := A.lower_three
  have hi := A.full_size rfl
  by_cases d : finrank K (fullMaps a η) = 4
  · obtain ⟨T,U,h⟩ := A.saturate le_rfl d (fun f _ => mapped_full a η f)
    exact ⟨_,T,U,h,le_rfl,d⟩
  have three : finrank K (fullMaps a η) = 3 := by omega
  by_contra nf
  obtain ⟨y,out,fx⟩ := corrections C A three nf
  obtain ⟨b₀,c₀,good⟩ := choose_columns A.window.prep.hη out
  obtain ⟨α,s,hb₀⟩ := fx b₀
  obtain ⟨β,t,hc₀⟩ := fx c₀
  let b := b₀ - α • y
  let c := c₀ - β • y
  have hb : C.Corrected b s := hb₀
  have hc : C.Corrected c t := hc₀
  have sep : Separating η y b c := good α β
  obtain ⟨N,dn,all⟩ := three_words C A three b s c t hb hc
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


theorem fixed_setup [IsAlgClosed K] (A : Data a η S 7) (six : finrank K (fullZ a η) = 6) :
    ∃ v, Fixed a η v ∧ Nonempty (Common a η) := by
  obtain ⟨T,v,h,C⟩ := start A six
  exact ⟨v,fixed_of_seven h C.some,C⟩

end
end Length39.Section
#print axioms Length39.Section.fixed_of_seven
#print axioms Length39.Section.fixed_setup
