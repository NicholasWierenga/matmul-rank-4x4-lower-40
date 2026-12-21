module

public import LineVariable40

@[expose] public section

/-! When the projected space is the restriction of three fixed maps, a varied pair of centers cannot meet at a rank drop with a single multiplier class. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Last.Setting Length39.Section
variable {D : Submodule K (Maps K)} {G : Set I}

theorem quiet_cap (same : High39.Last.Class a η G) (rect : RectBound K 3 33) [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (N : Submodule K (I → K)) (sub : N ≤ quiet a η) (i : I) (hi : i ∈ G) :
    finrank K (coordinateSection K N G) ≤ 1 := by
  let T := coordinateEval (coordinateSection K N G) i
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro y hy
    obtain ⟨yn,supp⟩ := mem_coordinateSection.mp y.property
    have yi : y.val i = 0 := hy
    by_contra nn
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show y.val ≠ 0 from fun h => nn (Subtype.ext h))
    have act (k : I) (hk : y.val k ≠ 0) : k ∈ G \ {i} :=
      ⟨by_contra (fun e => hk (supp k e)),fun h => hk ((congrArg y.val h).trans yi)⟩
    have silent : gammaOut a y.val = 0 := by
      obtain ⟨r,ru⟩ := a.exists_normalizing_row η prep.hη prep.h1
      have e : words a η r = 1 := funext (fun k => (words_apply a η r k).trans (ru k))
      have h : gammaOut a (words a η r * y.val) = 0 := quiet_iff.mp (sub yn) r
      rwa [e,one_mul] at h
    apply Length39.no_redundancy hr y.val silent j hj
    intro k hk
    rcases split same rect prep hr i hi with all|few
    · exact (all _ (act k hk).1).trans (all _ (act j hj).1).symm
    have tiny : (G \ {i}).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by
      rw [Set.ncard_sdiff_singleton_of_mem hi]; omega)
    exact congrArg a.U (tiny (act k hk) (act j hj))
  rw [← LinearMap.finrank_range_of_inj inj]
  exact T.range.finrank_le.trans_eq (finrank_self K)


structure FixedJump (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    (D : Submodule K (Maps K)) : Prop where
  fields : FixedCharts a η S D
  jump : Jump a η S 4 v
  rect : RectBound K 3 33
  generic : ∀ f ∈ S, Projected.PairFree a η f
  silent : lifted a η S v ≤ quiet a η

abbrev valueAt (a : Square K I) (η v f : V K) := values (globalDefect a η) v f
abbrev slot (a : Square K I) (η r : V K) := {i | words a η r i = 0}

namespace FixedJump
variable (A : FixedJump a η S v D)
include A

theorem spread (hf : f ∈ S) (hg : g ∈ S)
    (rf : f ⬝ᵥ r = 0) (rg : g ⬝ᵥ r = 0) (diff : valueAt a η v f ≠ valueAt a η v g) :
    2 ≤ finrank K (defects a η (atRow S r) v) := by
  have ht : f ∈ atRow S r := ⟨hf,(dotProduct_comm r f).trans rf⟩
  have ht' : g ∈ atRow S r := ⟨hg,(dotProduct_comm r g).trans rg⟩
  by_contra! low
  have eq (x : V K) (hx : x ∈ atRow S r) :
      valueAt a η v x = defects a η (atRow S r) v :=
    Submodule.eq_of_le_of_finrank_le (in_values hx)
      ((Nat.le_of_lt_succ low).trans_eq (A.jump.band.values_dim x hx.1).symm)
  exact diff ((eq f ht).trans (eq g ht').symm)

theorem regular_of_class [Infinite K] (hf : f ∈ S) (hg : g ∈ S)
    (rf : f ⬝ᵥ r = 0) (rg : g ⬝ᵥ r = 0) (rn : r ≠ 0)
    (diff : valueAt a η v f ≠ valueAt a η v g)
    (same : High39.Last.Class a η (slot a η r)) :
    finrank K (rowQ a η f ⟨r,rf⟩).ker ≤ 1 := by
  by_contra! high
  let w : coordinateHyperplane f := ⟨r,rf⟩
  have big := A.spread hf hg rf rg diff
  have kill := supported_projection A.jump A.fields.fixed hf
    (w:=w) (fun e => rn (congrArg Subtype.val e)) high big
  let N := pool a η (atRow S r)
  let M := LinearMap.mulLeft K (words a η r)
  let L := lifted a η S v
  have sub : N ≤ L := le_trans (iSup_le fun g => fibre_in _ _ g.property.1) A.jump.pool_le
  have into : N ⊓ M.ker ≤ coordinateSection K L (slot a η r) := by
    intro x hx
    refine mem_coordinateSection.mpr ⟨sub hx.1,fun i hi => ?_⟩
    exact (mul_eq_zero.mp (congrFun (show words a η r * x = 0 from hx.2) i)).resolve_left hi
  have size : 2 ≤ finrank K (coordinateSection K L (slot a η r)) :=
    ((big.trans_eq (congrArg (fun Q : Submodule K (QuotB a η) => finrank K Q) kill.symm)).trans
      (Submodule.finrank_map_le _ _)).trans (Submodule.finrank_mono into)
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 2).trans size))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp xn
  have live : i ∈ slot a η r := by_contra fun out => hi ((mem_coordinateSection.mp hx).2 i out)
  have cap := quiet_cap same A.rect A.jump.window.prep A.fields.base.data.size L A.silent i live
  exact (by decide : ¬ (2:ℕ) ≤ 1) (size.trans cap)

theorem inject_at [Infinite K] (hf : f ∈ S) (hg : g ∈ S)
    (rf : f ⬝ᵥ r = 0) (rg : g ⬝ᵥ r = 0) (rn : r ≠ 0)
    (diff : valueAt a η v f ≠ valueAt a η v g)
    (same : High39.Last.Class a η (slot a η r)) : Function.Injective (evalAt D r) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have bound := A.regular_of_class hf hg rf rg rn diff same
  let V' := coordinateOrthogonal (evalAt D r).range
  have sub : V' ≤ (rowQ a η f ⟨r,rf⟩).ker := by
    intro b hb
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro F
    obtain ⟨L,hL,e⟩ := (A.fields.fixed f hf).ge F.property
    change F.val ⟨r,rf⟩ ⬝ᵥ b = 0
    rw [← e]
    exact hb _ ⟨⟨_,hL⟩,rfl⟩
  have low := (Submodule.finrank_mono sub).trans bound
  unfold V' at low
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at low
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  exact (show ∀ x y z : ℕ, 4 - x ≤ 1 → x+y=z → z=3 → y=0 by omega) _ _ _
    low (evalAt D r).finrank_range_add_finrank_ker A.fields.dim

end FixedJump

end
end Length39.Four
