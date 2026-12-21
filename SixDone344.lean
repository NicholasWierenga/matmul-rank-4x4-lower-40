module

public import SixFixed344
public import SixForce344

@[expose] public section

/-! Exclusion of second-conductor dimension six at length 32
on a nonempty polynomial open set. -/

namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart

namespace Spec
variable [IsAlgClosed K] [CharZero K]
variable {c : I → Kˣ} {h : Chart (a.rescale c) η} {s : Spec h}
variable (many : Thick (realized a s.key))
include many

theorem every_two (i : I) : (a.U i).rank ≤ 2 := by
  by_cases on : h.onConic i
  · exact rank_two many i on
  by_contra! big
  obtain ⟨v,hv⟩ := s.axes
  have sur := coeff_surj v i (a:=a) big
  apply s.no_axes hv _ sur
  intro k off
  apply axis_map sur (s.fit_regular (s.fit_of hv k off))
  apply many.cross
  rintro θ ⟨c',h',s',eq⟩
  have align := keeps eq.symm hv
  exact s'.fit_ratio
    (s'.fit_of align i (fun e => on ((conic_eq eq i).mp e)))
    (s'.fit_of align k (fun e => off ((conic_eq eq k).mp e)))

theorem impossible : False := by
  let L := liveSet (a.rescale c) η
  have bound (i : I) : (a.U i).rank + (if i ∈ L then 1 else 0) ≤ 2 := by
    by_cases hi : i ∈ L
    · rw [ite_eq_left hi]
      exact Nat.succ_le_succ (live_rank many i hi)
    rw [ite_eq_right hi,add_zero]
    exact every_two many i
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at sum
  have e : Finset.univ.filter (fun i => i ∈ L) = L.toFinset := by ext;simp
  simp only [e,Finset.sum_const,Finset.card_univ,s.hr,Set.toFinset_card,Set.fintypeCard_eq_ncard,
    smul_eq_mul,mul_one] at sum
  have lo : 48 ≤ ∑ i, (a.U i).rank := Rank334.cross_sum a
  have active : 17 ≤ L.ncard := s.seventeen
  omega

end Spec
end Chart

open Chart

theorem avoid_six [IsAlgClosed K] [CharZero K] (a : Rect K I)
    (hr : Fintype.card I = 32) (hn : a.toCoefficients.NonzeroTerms) :
    ∃ p : MvPolynomial (Fin 4) K, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
      ∀ c, Frame (a.rescale c) y → False := by
  by_contra! bad
  have many : Thick (fun y => ∃ c, Frame (a.rescale c) y) := by
    intro p pn
    obtain ⟨θ,ne,c,r,_⟩ := bad p pn
    exact ⟨θ,⟨c,r⟩,ne⟩
  obtain ⟨k,dense⟩ := enough hr hn many
  obtain ⟨θ,c,h,s,eq⟩ := dense.some
  exact Spec.impossible (s:=s) (by rw [eq];exact dense)

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.avoid_six
