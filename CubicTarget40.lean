module

public import CubicCost40
public import OccupiedCode39

@[expose] public section

/-! The moments span at least three output rows. A chart must
detect at least one column through these rows. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

namespace Event
variable [IsAlgClosed K] (A : Event a η S)
include A


theorem large_target : 3 ≤ finrank K A.Y := by
  obtain ⟨g,_,c,J,R,G⟩ := choose_good A.base
  let b := a.rescale c
  have d : finrank K (Rank344.D b η) = 2 := (first_dim_scale _ _ c).trans A.d
  have e : finrank K (Rank344.E b η) = 5 := by
    unfold b
    rw [star_scale,LinearEquiv.finrank_map_eq,A.e]
  have rows (C : Chart K) (hc : C ∈ starImage b η J) (u : P3 K) : u ᵥ* C ∈ A.Y := by
    obtain ⟨M,hM,rfl⟩ := hc
    change u ᵥ* (J*M) ∈ A.Y
    rw [← vecMul_vecMul]
    exact A.row M ((phys_scale a η c).le hM) _
  have cap := star_product b η J R G.rd.core A.Y rows
  rw [G.star_dim e.ge,e] at cap
  have price := extra_product G.rd.core G.size
  have first := (projected_budget G.rd.core G.size).1
  rw [G.dim] at first
  by_contra! small
  have dim : finrank K (M3 b η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ G.rd.core.hη
      (rows_inj _ _ G.rd.core.hR))]
    simp [P3]
  have n := code_dim b η A.Y G.rd.core.hη
  have rise := coordinate_product_growth_of_noZeroDivisors (M3 b η J) (fixedCode b η A.Y)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun _ hm _ hw => G.rd.core.hnz _ (M_sub _ _ _ hm) _ (code_sub _ _ _ hw))
  unfold b at d cap rise dim n
  omega

theorem sizes : 4 ≤ finrank K A.U ∧ finrank K A.U ≤ 5 := by
  have h := A.dimensions
  have l := A.large_target
  have u := A.Y.finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at u
  omega

omit A [IsAlgClosed K] in
theorem in_code {Y : Submodule K (V K)} {z : I → K} (hz : z ∈ atZ a η f)
    (fv : f ⬝ᵥ v = 0) (off : ∀ x ∈ Y, ∀ y, (block a η z v *ᵥ y) ⬝ᵥ x = 0) :
    words a η v * z ∈ fixedCode a η Y := by
  refine ⟨_,⟨block_mem a η hz fv,(Submodule.mem_iInf _).mpr ?_⟩,block_beta a η hz fv⟩
  intro x
  apply LinearMap.mem_ker.mpr
  exact blocked_matrix (fun y => off x.val x.property y)

theorem detected (hf : f ∈ S) :
    1 ≤ finrank K (visible A.model.L (projectedMaps a η f)).range := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units A.base.win A.base.size hf
  have ff : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have df := A.base.win.dim _ hf
  have dc := code_dim a η A.Y A.base.win.prep.hη
  have big := A.large_target
  have m : finrank K (dirs a η f) = 3 := by
    rw [dirs,← (Submodule.equivMapOfInjective _ (words_injective a η
      A.base.win.prep.hη) _).finrank_eq]
    exact Nat.add_right_cancel (hyper_dim _ (A.base.win.center _ hf).1)
  have hi := coordinate_product_growth_of_noZeroDivisors (dirs a η f) (atZ a η f)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (Section.alive_product A.base.win ⟨_,ff⟩ live)
  apply Submodule.one_le_finrank_iff.mpr
  intro bot
  have inc : dirs a η f * atZ a η f ≤ fixedCode a η A.Y := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu,rfl⟩ z hz
    apply in_code hz hu
    rintro _ ⟨g,hg,rfl⟩ y
    let D : projectedMaps a η f := ⟨_,projected_in hz y⟩
    have e : visible A.model.L (projectedMaps a η f) D = 0 := bot.le ⟨D,rfl⟩
    exact (visible_val (L:=A.model.L) D ⟨u,hu⟩ ⟨g,hg⟩).symm.trans (congrFun (congrFun e _) _)
  have bound := Submodule.finrank_mono inc
  omega

theorem readings (hf : f ∈ S) :
    6 ≤ finrank K A.U + finrank K (visible A.model.L (projectedMaps a η f)).range := by
  have dim := A.dimensions
  have sz := A.sizes
  by_cases five : finrank K A.U = 5
  · have low := A.detected hf
    omega
  have full : A.Y = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [show finrank K (V K) = 4 by simp [V]];omega)
  have inj : Function.Injective (visible A.model.L (projectedMaps a η f)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro D h
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    by_contra hn
    have ne : D.val u ≠ 0 := hn
    obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ ne
    obtain ⟨g,hg,rfl⟩ := full.ge (show y ∈ ⊤ from trivial)
    have z : D.val u ⬝ᵥ A.model.L g = 0 :=
      (visible_val (L:=A.model.L) D u ⟨g,hg⟩).symm.trans (congrFun (congrFun h _) _)
    exact zero_ne_one (z.symm.trans ((dotProduct_comm _ _).trans hy))
  rw [LinearMap.finrank_range_of_inj inj]
  have := A.two _ hf
  omega

theorem product_cap (hf : f ∈ S) {u v : coordinateHyperplane f}
    (cop : Coprime (A.chart f u) (A.chart f v)) :
    finrank K (raw A.U (A.chart f)) ≤ finrank K A.U + 5 := by
  have c := score (A.chart_mem f) cop (A.fitting hf)
    (show A.U ≤ H K 7 from inf_le_right) inf_le_left
  have r := A.readings hf
  omega

end Event

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Event.product_cap
