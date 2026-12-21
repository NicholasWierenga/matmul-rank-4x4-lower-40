module

public import PairCost39

@[expose] public section

/-! At any jump, five or more physical maps force evaluation
rank at least three everywhere, by the joint test. -/
namespace Length39.Joint
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests Length39.Projected


theorem two_tested [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 39)
    (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0)
    (x y : V K) (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    6 ≤ finrank K ((chartSpan a η f).map (doubleAt w x y)) := by
  classical
  obtain ⟨fn,c,J,R,_,rd,_⟩ := G.center f hf
  obtain ⟨u,hu⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge w.property
  have un : u ≠ 0 := fun h => wn (Subtype.ext (hu.symm.trans (by rw [h,map_zero];rfl)))
  let B := a.rescale c
  have nz : word B η J u ≠ 0 := fun h => un (word_injective _ _ _ rd.core.hη
    (rows_inj _ _ rd.core.hR) (h.trans (map_zero _).symm))
  have small := core_bound B η J R rd.core rd.nonzero hr {i | words B η w.val i = 0}
    (word B η J u) ⟨_,rfl⟩ nz (fun i h => by
      change words B η w.val i = 0 at h
      rw [← hu] at h
      exact h)
  apply tested _ xn out small
  intro i
  rw [← atom B η w.val x i,← atom B η w.val y i]
  unfold B
  rw [same_dual]
  exact ⟨_,⟨_,⟨Pi.single i 1,rfl⟩,rfl⟩,rfl⟩

theorem large_profile [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 39)
    (few : finrank K (fullZ a η) < n) (hf : f ∈ S)
    (many : 5 ≤ finrank K (projectedMaps a η f)) : ChartProfile a η f := by
  let D := projectedMaps a η f
  let H := coordinateHyperplane f
  have dim : finrank K H = 3 := Nat.add_right_cancel (hyper_dim _ (G.center _ hf).1)
  have inc : both D H.subtype ≤ chartSpan a η f :=
    include_all a η (atZ a η f) H.subtype
      (fun _ h u => block_beta a η h u.property) G.prep.hη _ le_rfl
  have small := chart_cap G.prep hr f (by rw [G.dim f hf];exact few)
  refine ⟨dim,Submodule.subtype_injective _,?_,inc,small,Projected.eval G hr hf⟩
  intro w wn
  let L := (Q D w).ker
  by_contra! bad
  have big : 2 ≤ finrank K L := bad
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
    (show 1 ≤ finrank K L by omega))
  have le : Submodule.span K {x} < L := by
    apply lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    intro back
    have h := (Submodule.finrank_mono back).trans_eq (finrank_span_singleton xn)
    omega
  obtain ⟨y,hy,out⟩ := IsConcreteLE.exists_of_lt le
  have cap := pair_cost D H.subtype _ inc many dim (Submodule.subtype_injective _)
    (show H.subtype w ≠ 0 from fun e => wn (Subtype.ext e))
    (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy) (two_tested G hr hf w wn x y xn out)
  exact (by decide : ¬ (27:ℕ) ≤ 26) (cap.trans small)

end
end Length39.Joint
#print axioms Length39.Joint.large_profile
