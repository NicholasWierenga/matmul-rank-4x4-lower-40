module

public import FourLift344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Chart
variable (c : Chart a η) [IsAlgClosed K]
variable (thin : Gen.Thin a.V η) (good : Columns.Good c.middle η)
include thin good

theorem quad_total (z) (hz : z ∈ total a η) :
    c.quad * z ∈ second a η := by
  have le : total a η ≤ (second a η).comap (LinearMap.mulLeft K c.quad) := by
    apply iSup_le
    intro g
    rw [Submodule.map_le_iff_le_comap,c.L_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨f,u,v,rfl⟩
    change c.quad * coeff a η g.val (skew f u v) ∈ second a η
    rw [skew_coeff,mul_sub,mul_left_comm,mul_left_comm c.quad]
    exact (second a η).sub_mem (Submodule.mul_mem_mul (mem _) (c.lift_read thin good _ _))
      (Submodule.mul_mem_mul (mem _) (c.lift_read thin good _ _))
  exact le hz

theorem impossible (safe : initialSafe a η) (nz : ∀ i, a.V i ≠ 0) : False := by
  let X := total a η
  let Y := second a η
  let f := (restrict (K:=K) c.onSet).domRestrict X
  let g := (restrict (K:=K) c.onSet).domRestrict Y
  have image : f.range ≤ g.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨w,hw,e⟩ := c.interpolate thin safe nz x.val x.property
    have le : delta a η ≤ Y :=
      (le_mul_of_one_mem _ _ c.h.n.one).trans (le_mul_of_one_mem _ _ c.h.n.one)
    exact ⟨⟨w,le hw⟩,funext fun i => (e i.val i.property).symm⟩
  let p := ((LinearMap.mulLeft K c.quad).domRestrict X).codRestrict Y
    (fun x => c.quad_total thin good x.val x.property)
  have sub : f.ker.map p ≤ g.ker := by
    rintro _ ⟨x,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    exact mul_eq_zero_of_left (show c.quad i.val = 0 from i.property) _
  have inj : Function.Injective (p.domRestrict f.ker) := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : c.quad i = 0
    · have ex : x.val.val i = 0 := congrFun (LinearMap.mem_ker.mp x.property) ⟨i,hi⟩
      have ey : y.val.val i = 0 := congrFun (LinearMap.mem_ker.mp y.property) ⟨i,hi⟩
      exact ex.trans ey.symm
    exact mul_left_cancel₀ hi (congrFun (congrArg Subtype.val e) i)
  have d := Submodule.finrank_mono sub
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj] at d
  have r := Nat.add_le_add (Submodule.finrank_mono image) d
  rw [f.finrank_range_add_finrank_ker,g.finrank_range_add_finrank_ker] at r
  have bad := (reconstruct_size c.h).trans (r.trans c.seven)
  rw [c.sizes.1] at bad
  omega

end Chart

theorem avoid_four [IsAlgClosed K] [CharZero K] (a : Rect K I)
    (hn : a.toCoefficients.NonzeroTerms) :
    ∃ p : MvPolynomial (Fin 4) K, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
      initialSafe a y → ∀ u, Frame (a.rescale u) y → False := by
  have good := Gen.all (fun G : Set I => Columns.generic fun i : G => a.V i.val)
  obtain ⟨p,hp,ok⟩ := (Gen.thin a.V).both good
  refine ⟨p,hp,?_⟩
  intro y hy safe u h
  obtain ⟨thin,all⟩ := ok _ hy
  obtain ⟨c⟩ := chart h
  exact c.impossible thin (all c.offSet) safe (fun i => (hn i).2.1)

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.avoid_four

