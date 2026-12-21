module

public import ScaleLow344

@[expose] public section

/-! In the six-word case no two-dimensional space of directions
can block the same plane. Even a common blocked line would
force such a coincidence by projecting a symmetric family. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

theorem no_plane (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (U : Submodule K (Three K)) (hu : 2 ≤ finrank K U)
    (L : Submodule K (V K)) (hl : 2 ≤ finrank K L)
    (same : ∀ u ∈ U, L ≤ blocked (B a η) u) : False := by
  let P := U.map (rectWord a η)
  have sub : P ≤ M a η := by
    rw [← rectWord_range a η n.nonzero]
    exact LinearMap.map_le_range
  have d : 2 ≤ finrank K P := by
    unfold P
    rw [← (Submodule.equivMapOfInjective _ (rectWord_inj a η n.nonzero) _).finrank_eq]
    exact hu
  have into : P * Z a η ≤ Eighteen.rowCode a η L := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hu,rfl⟩ z hz
    let t : Z a η := ⟨z,hz⟩
    refine ⟨B a η t u,?_,a.betaOnLinearInto_secondConductor η t u⟩
    change B a η t u ∈ smallRows η L
    rw [smallRows,Submodule.mem_iInf]
    intro x
    exact mem_blocked.mp (same u hu x.property) t
  have cap := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η n.nonzero L)
  have upper := (Submodule.finrank_mono into).trans cap
  have nz (x) (hx : x ∈ P) (w) (hw : w ∈ Z a η) (h : x*w = 0) : x = 0 ∨ w = 0 :=
    n.nz _ (sub hx) _ (conductor_le_of_one_mem (rectB a η) _ n.one hw) h
  have lower := coordinate_product_growth_of_noZeroDivisors P (Z a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) nz
  omega

theorem no_line [IsAlgClosed K] (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (he : finrank K (E a η) = 4)
    (L : Submodule K (V K)) (hl : finrank K L = 1) :
    ¬ ∀ u, L ≤ blocked (B a η) u := by
  intro common
  have hu : finrank K (Three K) = 3 := by simp [Three]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η n.nonzero
    omega
  have bnz := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  have cap := reduced_cap4 (B a η) L common bnz hs hf (show 4 ≤ finrank K (Z a η) by omega) hl
  have free := reduced_free (B a η) L common hl (fixed_one n (by omega))
  have hs' : finrank K (V K ⧸ L) = 3 := by rw [Submodule.finrank_quotient,hs,hl]
  have small := Five39.quotient_small hu hs' _ cap free _ (reduced_joint _ L common)
  let R := moduloLine (Three K) L
  have live : ∃ d u, R (Yrect a η d u) ≠ 0 := by
    by_contra! zero
    have sub : Rank344.H a η ≤ R.ker := by
      rw [Yrect_span a η n.nonzero]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨d,u⟩,rfl⟩
      exact zero d u
    have all (C) (hc : C ∈ Rank344.H a η) : C.range ≤ L := by
      rintro _ ⟨x,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp
        (DFunLike.congr_fun (LinearMap.mem_ker.mp (sub hc)) x)
    have h := range_in_line_dim all
    rw [Rank344.dim_H,he,hu,hl] at h
    omega
  obtain ⟨d,u,hn⟩ := live
  let C := Yrect a η d u
  let T := R C
  have joint (x) := H_sym _ _ n.nonzero (Yrect_mem a η n.nonzero d x)
  have one := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show T ∈ (jointSymmetrizer (B a η)).map R from ⟨C,joint u,rfl⟩))
    (small.trans_eq (finrank_span_singleton hn).symm)
  have sub : T.range ≤ Submodule.span K {T u} := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (one.ge
      (show R (Yrect a η d v) ∈ (jointSymmetrizer (B a η)).map R from ⟨_,joint v,rfl⟩))
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    calc
      c • T u = R (Yrect a η d v) u := DFunLike.congr_fun e u
      _ = T v := congrArg L.mkQ (Yrect_sym a η n.nonzero d v u)
  have lower : 2 ≤ finrank K T.ker := by
    have le : finrank K T.range ≤ 1 := by
      apply (Submodule.finrank_mono sub).trans
      by_cases h : T u = 0
      · rw [h,Submodule.span_zero_singleton,finrank_bot];omega
      exact (finrank_span_singleton h).le
    have t := T.finrank_range_add_finrank_ker
    omega
  have ex : ∃ x, C x ∉ L := by
    by_contra! h
    apply hn
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x)
  obtain ⟨x,hx⟩ := ex
  apply no_plane n hz T.ker lower (L ⊔ Submodule.span K {C x})
    (by rw [Submodule.finrank_sup_span_singleton hx,hl])
  intro v hv
  apply sup_le (common v)
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply mem_blocked.mpr
  intro z
  change B a η z v (Yrect a η d u x) = 0
  rw [joint u z v x]
  exact mem_blocked.mp (common x ((Submodule.Quotient.mk_eq_zero _).mp
    (LinearMap.mem_ker.mp hv))) z

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.no_line
