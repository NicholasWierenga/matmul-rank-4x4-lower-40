module

public import SevenFamily

@[expose] public section

/-! With four maps and rank at least three at every nonzero
projected row, two rows suffice to test a full map. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

structure System (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    (D : Submodule K (Maps K)) : Prop where
  base : Family a η S 7 v
  fixed : Settled a η S D
  sub : fullMaps a η ≤ D
  dim : finrank K D = 4

namespace System
variable [IsAlgClosed K] (A : System a η S v D)
include A

theorem high (hf : f ∈ S) (u : V K) (un : u ≠ 0) (fu : f ⬝ᵥ u = 0) :
    3 ≤ finrank K (rowRead D u).range := by
  let w : coordinateHyperplane f := ⟨u,fu⟩
  have lo := A.base.projected_three rfl hf w (fun e => un (congrArg Subtype.val e))
  apply lo.trans
  apply Submodule.finrank_mono
  rintro _ ⟨F,rfl⟩
  obtain ⟨G,hG,e⟩ := (A.fixed f hf).ge F.property
  exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩

theorem detect (hf : f ∈ S) :
    Function.Injective ((restrict f).domRestrict D) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let T := (restrict f).domRestrict D
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=D)
    (V₂:=coordinateHyperplane f →ₗ[K] V K) T
  have high : finrank K T.range = 4 := by
    unfold T
    rw [LinearMap.range_domRestrict,A.fixed _ hf,A.base.four hf]
  rw [high,A.dim] at dim
  have bot : T.ker = ⊥ := Submodule.finrank_eq_zero.mp (Nat.add_left_cancel
    (show 4 + finrank K T.ker = 4 + 0 from dim))
  exact LinearMap.ker_eq_bot.mp bot

abbrev pair (D : Submodule K (Maps K)) (u r : V K) := (rowRead D u).prod (rowRead D r)

theorem two_rows (hf : f ∈ S) :
    ∃ p q : V K, p ≠ 0 ∧ q ≠ 0 ∧ f ⬝ᵥ p = 0 ∧ f ⬝ᵥ q = 0 ∧
      Function.Injective (pair D p q) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.base.window A.base.size hf
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  by_cases empty : (rowRead D p).ker = ⊥
  · exact ⟨p,p,pn,pn,fp,fp,fun _ _ e => (LinearMap.ker_eq_bot.mp empty) (congrArg Prod.fst e)⟩
  obtain ⟨F,hF,fn⟩ := (Submodule.ne_bot_iff _).mp empty
  have low := A.high hf p pn fp
  have dim := (rowRead D p).finrank_range_add_finrank_ker
  rw [A.dim] at dim
  have tiny : finrank K (rowRead D p).ker ≤ 1 :=
    (show ∀ i k : ℕ, 3 ≤ i → i+k=4 → k≤1 by omega) _ _ low dim
  have sub : Submodule.span K {F} ≤ (rowRead D p).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hF
  have eq := Submodule.eq_of_le_of_finrank_le sub (tiny.trans_eq (finrank_span_singleton fn).symm)
  have ne : restrict f F.val ≠ 0 :=
    fun e => fn (A.detect hf (e.trans (map_zero ((restrict f).domRestrict D)).symm))
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp ne
  have fw : F.val w.val ≠ 0 := hw
  refine ⟨p,w.val,pn,fun h => fw (by rw [h,map_zero]),fp,w.property,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro G h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show G ∈ (rowRead D p).ker from congrArg Prod.fst h))
  have e : c • F.val w.val = 0 := congrArg Prod.snd h
  rw [(smul_eq_zero.mp e).resolve_right fw,zero_smul]

end System
end
end Length39.Section
