module

public import ThreeLeft

@[expose] public section

/-! An injective pencil over an algebraically closed field has
zero intersection of all its images. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
omit [FiniteDimensional K Y] in
theorem no_common [IsAlgClosed K] (A B : X →ₗ[K] Y) (bi : Function.Injective B)
    (inj : ∀ c : K, Function.Injective (A - c • B))
    (q : Y) (qb : q ∈ B.range) (mem : ∀ c : K, q ∈ (A-c • B).range) : q = 0 := by
  obtain ⟨y,rfl⟩ := qb
  choose x hx using mem
  let T := B.leftInverse.comp A
  have rule (c : K) : A (x c) = B (y+c • x c) := by
    have e : A (x c) - c • B (x c) = B y := hx c
    rw [map_add,map_smul,← sub_eq_iff_eq_add]
    exact e
  have ev (c : K) : T (x c) = y + c • x c := by
    rw [LinearMap.comp_apply,rule,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr bi)]
  let W := Submodule.span K (Set.range x)
  have inW (c : K) : x c ∈ W := Submodule.subset_span (Set.mem_range_self _)
  have yw : y ∈ W := by
    apply resolvent_span T W
    intro c hc z hz
    have e : shifted T c (x c) = y := by
      change T (x c) - c • x c = y
      rw [ev,add_sub_cancel_right]
    rw [regular_inj T c hc (hz.trans e.symm)]
    exact inW c
  have stable : W ≤ W.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    change T (x c) ∈ W
    rw [ev]
    exact W.add_mem yw (W.smul_mem _ (inW c))
  have matchA : W ≤ (A-B.comp T).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,rfl⟩
    change (A-B.comp T) (x c) = 0
    rw [LinearMap.sub_apply,LinearMap.comp_apply,ev,rule,sub_self]
  by_contra bad
  let S : End K W := (T.domRestrict W).codRestrict W (fun v => stable v.property)
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    (W.ne_bot_iff.mpr ⟨y,yw,fun e => bad (by rw [e,map_zero])⟩)
  obtain ⟨c,hc⟩ := S.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have eq : A v.val = B (T v.val) := sub_eq_zero.mp (LinearMap.mem_ker.mp (matchA v.property))
  have e : T v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  apply hv.2
  exact Subtype.ext (inj c (show (A-c • B) v.val = (A-c • B) 0 by
    rw [map_zero,LinearMap.sub_apply,LinearMap.smul_apply,eq,e,map_smul,sub_self]))

end
end High39.Planes
