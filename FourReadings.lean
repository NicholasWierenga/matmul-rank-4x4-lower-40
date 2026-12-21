module

public import QuietBudget
public import PhysicalColumns

@[expose] public section

/-! The common defect enforces a physical rank at most four
both on the full conductor and on each projected one. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

abbrev fullMaps (a : Square K I) (η : V K) := physical a η (fullZ a η) (LinearMap.id : End K (V K))

abbrev projectedMaps (a : Square K I) (η f : V K) :=
  physical a η (atZ a η f) (coordinateHyperplane f).subtype

variable {R : Test K} {c : I → Kˣ} {X : Type*} [AddCommGroup X] [Module K X]
  [FiniteDimensional K X]

theorem numbers [Infinite K] (hr : Fintype.card I = 38)
    (rd : Ready (a.rescale c) η J R f) :
    (∀ u : P3 K, u ≠ 0 → ∀ b : V K, b ≠ 0 →
      3 ≤ finrank K (evaluatedDual a η (u ᵥ* J) b)) ∧
    ∃ p : P3 K, p ᵥ* J ≠ 0 ∧ ∀ b : V K, b ≠ 0 →
      finrank K (evaluatedDual a η (p ᵥ* J) b) = 4 := by
  constructor
  · intro u un b bn
    rw [evaluatedDual,← same_dual c]
    exact eval_lower rd hr un bn
  obtain ⟨p,hp⟩ := rd.core.h1
  have one : words (a.rescale c) η (p ᵥ* J) = 1 := hp
  have pn : p ᵥ* J ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    intro bad
    rw [bad,map_zero] at one
    exact zero_ne_one (congrFun one i)
  refine ⟨p,pn,?_⟩
  intro b bn
  rw [evaluatedDual,← same_dual c]
  exact Transfer.full_eval rd.nonzero hr bn (by simp [one])

namespace Setting
variable [IsAlgClosed K] (A : Setting a η S v)
include A

theorem chart_physical (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1)
    (rd : Ready (a.rescale c) η J R f) (N : Submodule K (I → K))
    (U : X →ₗ[K] V K) (inj : Function.Injective U)
    (source : ∀ z ∈ N, ∀ u, a.toCoefficients.beta (block a η z (U u)) = words a η (U u) * z)
    (P : P3 K →ₗ[K] X) (chart : ∀ u, U (P u) = u ᵥ* J) :
    finrank K (physical a η N U) ≤ 4 := by
  have pi : Function.Injective P := fun u w e => rows_inj _ _ rd.core.hR
    ((chart u).symm.trans ((congrArg U e).trans (chart w)))
  have bound : finrank K (tests a η U) ≤ 25 :=
    (Submodule.finrank_map_le _ _).trans (A.budget25 hr one)
  obtain ⟨low,p,pn,high⟩ := numbers hr rd
  refine Tests.four_bound (physical a η N U) U inj P pi (tests a η U)
    (include_all a η N U source A.window.prep.hη) bound ?_ (P p) (by rw [chart];exact pn) ?_
  · intro u un b bn
    rw [at_tests,chart]
    exact low u un b bn
  intro b bn
  rw [at_tests,chart]
  exact high b bn

theorem full_physical (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1) :
    finrank K (fullMaps a η) ≤ 4 := by
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.window.center _ hf
  exact A.chart_physical hr one rd _ _ Function.injective_id
    (fun z hz u => beta_realize a η ⟨z,hz⟩ u) J.vecMulLinear (fun _ => rfl)

theorem projected_physical (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1)
    (hf : f ∈ S) : finrank K (projectedMaps a η f) ≤ 4 := by
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.window.center _ hf
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro u
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  exact A.chart_physical hr one rd _ _ (coordinateHyperplane f).subtype_injective
    (fun z hz u => block_beta a η hz u.property) P (fun _ => rfl)

end Setting
end
end High39.Last
#print axioms High39.Last.Setting.budget25
#print axioms High39.Last.Setting.full_physical
#print axioms High39.Last.Setting.projected_physical
