module

public import AtMostFour40
public import QuadraticLower40
public import LowFive40
public import CommonLift40
public import RegularDone40
public import NoPositive40
public import NoFourWide40
public import ThreeFull40
public import OneGeneric40
public import Bound33
public import ScalarForty

@[expose] public section

/-! Choose one column on which all the needed open conditions hold.
The differential argument also prescribes derivatives at this column. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Three Four.Relations
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K] [Uncountable K]

theorem reduce_to_three_maps (a : Square K I) (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39)
    (last : ∀ {b : Square K I} {η S}, Four.Relations.Narrow b η S → Global.Generic b η → False) : False := by
  have rect : RectBound K 3 33 := Rect33.rectangular_three
  have small {b : Square K I} {η T n} (A : Data b η T n) (g : Global.Generic b η) : n ≤ 3 := by
    have h := all_four rect A
    by_contra! high
    have eq : n = 4 := by omega
    subst n
    have full := Four.full_four A rect
    have lo := Four.three_full A rect full
    have hi := no_four_wide A rect full
    have eq : finrank K (fullMaps b η) = 3 := by
      rw [← Four.three_equal]
      exact le_antisymm (Nat.le_of_not_gt hi) lo
    exact last ⟨A,rect,full,eq⟩ g
  have bound : FullAtMost K I 3 := by
    intro b h
    obtain ⟨W,w,nw,work⟩ := data_open b h hr
    obtain ⟨T,t,nt,gen⟩ := Global.generic_open b
    refine ⟨_,w.inter t,meet_open _ _ w t nw nt,?_⟩
    rintro η ⟨hw,ht⟩
    obtain ⟨c,U,n,A⟩ := work η hw
    rw [← full_dim_rescale b η A.win.prep.hη c]
    exact A.possible.full.trans (small A (Global.scale (gen _ ht) c))
  obtain ⟨W,w,nw,data⟩ := data_open a hn hr
  obtain ⟨T,t,nt,generic⟩ := Polar.generic_open a
  obtain ⟨V',vo,vn,gen₀⟩ := Global.generic_open a
  obtain ⟨η,⟨⟨hw,ht⟩,hv⟩,free⟩ := free_open _
    ((entries_finite a).union (entries_finite a.rotate.rotate))
    ((W ∩ T) ∩ V') ((w.inter t).inter vo)
    (meet_open _ _ (w.inter t) vo (meet_open W T w t nw nt) vn)
  obtain ⟨c,S,n,A⟩ := data _ hw
  have rotate : FreeOver (entries a.rotate.rotate) η := by
    intro v
    obtain ⟨δ,z,d⟩ := free v
    exact ⟨δ,fun _ h => z _ (Or.inr h),d⟩
  have gen := Polar.scale (generic η ht) c
  have hi := small A (Global.scale (gen₀ η hv) c)
  have dense := dense_good rect bound hn rotate A hi
  have lo := Small.positive rect A dense
  by_cases low : n = 1
  · obtain ⟨_,_,_,_,_,G⟩ := Small.choose_refined A dense
    have d := Small.no_five rect A gen lo G
    have := (G.one rect low).1
    omega
  by_cases mid : n = 2
  · subst n
    obtain ⟨C,dim,lift⟩ := Small.lift_five rect (Small.free_low rect bound hn rotate A gen)
    exact Small.Loss.no_fixed_five A rect C dim lift
  have eq : n = 3 := by omega
  subst n
  by_cases zero : finrank K (fullZ (a.rescale c) η) = 0
  · apply Null.no_zero rect _ A gen dense zero
    intro v
    obtain ⟨δ,z,d⟩ := free v
    exact ⟨δ,fun _ h => z _ (Or.inl h),d⟩
  exact Three.no_positive A rect gen dense (by omega) (fun h => h.impossible rect gen)

end
end Length39
#print axioms Length39.reduce_to_three_maps
