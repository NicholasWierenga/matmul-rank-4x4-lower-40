module

public import RectFamily

@[expose] public section

/-! Only the equality case of second-conductor growth survives. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

open Rank344
variable [IsAlgClosed K]

theorem rect_fixed (he : 2 ≤ finrank K (E a η)) (n : Normal a η)
    (cap : ∀ u : Three K, u ≠ 0 → finrank K (blocked (a.secondConductorIntoFamily η) u) ≤ 1) :
    ∃ L : Submodule K (V K), finrank K L = 1 ∧ ∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u := by
  by_contra! none
  have free : ∀ L : Submodule K (V K), finrank K L = 1 →
      ¬∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u := by
    intro L hl h
    obtain ⟨u,hu⟩ := none L hl
    exact hu (h u)
  obtain ⟨d,hd⟩ := generated a η n.nonzero (by omega)
  obtain ⟨x,y,hx,hy,hz⟩ := Rank38.has_singular _ hd (Yrect_sym _ _ n.nonzero d)
  let X := Yrect a η d x
  have hm : X ∈ Rank344.H a η := Yrect_mem _ _ n.nonzero _ _
  have hj := H_sym a η n.nonzero
  have rank : finrank K X.range = 1 := (singular_line cap (hj hm) hx hy hz).2
  have dim : finrank K (Three K) = 3 := by simp [Three]
  have ln := one_singular_line dim _ cap free _ hj X hm rank
  have sub : Rank344.H a η ≤ Submodule.span K {X} := by
    rw [Yrect_span _ _ n.nonzero]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,u⟩,rfl⟩
    have sym := Yrect_sym a η n.nonzero w
    obtain ⟨p,q,hp,hq,hzero⟩ := Rank38.symmetric_zero _ sym
    have mem := ln _ (Yrect_mem a η n.nonzero w p) q hq hzero
    exact crosses_line dim _ X hx rank ln _ (Yrect_mem a η n.nonzero w) sym p hp mem u
  have small := Submodule.finrank_mono sub
  rw [Rank344.dim_H,finrank_span_singleton (show X ≠ 0 from hx)] at small
  omega

theorem line_small (n : Normal a η)
    (cap : ∀ u : Three K, u ≠ 0 → finrank K (blocked (a.secondConductorIntoFamily η) u) ≤ 1)
    (L : Submodule K (V K)) (hl : finrank K L = 1)
    (fixed : ∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u) :
    finrank K (E a η) ≤ 3 := by
  have line : ∀ u, u ≠ 0 → L = blocked (a.secondConductorIntoFamily η) u :=
    fun u hu => Submodule.eq_of_le_of_finrank_le (fixed u) ((cap u hu).trans_eq hl.symm)
  have hu : finrank K (Three K) = 3 := by simp [Three]
  have hs : finrank K (V K) = 4 := by simp [V]
  have sub (C) (hc : C ∈ Rank344.H a η) : C.range ≤ L := by
    rintro _ ⟨v,rfl⟩
    have lim : Rank344.H a η ≤ L.comap (LinearMap.applyₗ v) := by
      rw [Yrect_span _ _ n.nonzero]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨d,u⟩,rfl⟩
      exact common_sym_zero hu hs _ L hl line (Yrect a η d)
        (fun w => H_sym _ _ n.nonzero (Yrect_mem _ _ n.nonzero d w))
        (Yrect_sym _ _ n.nonzero d) u v
    exact lim hc
  have high := range_in_line_dim sub
  rw [Rank344.dim_H,hl,mul_one] at high
  exact high.trans hu.le

variable (hr : Fintype.card I = 31) (n : Normal a η)
include hr n

theorem second_ten : finrank K (Z a η) = 10 := by
  obtain ⟨lo,capZ,dsum⟩ := conductor_sizes a η hr n
  have hu : finrank K (Three K) = 3 := by simp [Three]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have ht := hyper_dim η n.nonzero
    omega
  have nz := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  by_contra ne
  have dn := Submodule.one_le_finrank_iff.mp
    (show 1 ≤ finrank K (D a η) by omega)
  have g := first_growth a η hr n dn
  by_cases high : 9 ≤ finrank K (Z a η)
  · obtain ⟨d,hd⟩ := generated a η n.nonzero (by omega)
    obtain ⟨x,y,hx,hy,hz⟩ := Rank38.has_singular _ hd (Yrect_sym _ _ n.nonzero d)
    exact hx (no_singular _ nz hu hs hf high (H_sym a η n.nonzero
      (Yrect_mem _ _ n.nonzero _ _)) hy hz)
  have cap := capacity _ nz hs hf lo
  obtain ⟨L,hl,fixed⟩ := rect_fixed a η (by omega) n cap
  have low := second_lower a η n (by omega)
  have hcap := fixed_cap a η n L hl fixed
  have small := line_small a η n cap L hl fixed
  omega

theorem second_fills : M a η * Z a η = rectB a η := by
  have z := second_ten a η hr n
  have grow := second_lower a η n (by omega)
  exact Submodule.eq_of_le_of_finrank_le (mul_conductor_le _ _)
    (by rw [rectB_size _ _ n.nonzero];omega)

end
end Rank39
