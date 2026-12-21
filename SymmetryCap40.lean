module

public import FirstRows40

@[expose] public section

/-! The local first conductor has dimension at most four when three physical maps have all evaluations of rank at least two. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


open Length39.Small
variable {I : Type*} [Fintype I] {a : Square K I} {η f : V K}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}

theorem cap_at_three [CharZero K] [IsAlgClosed K] (ok : AllRows T a η J) (tri : Triple T)
    (rect : RectBound K 3 33) (rd : Ready a η J Q f) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 4) : finrank K (D3 a η J) ≤ 4 := by
  by_contra! high
  have sym (d : D3 a η J) (u v : P3 K) : pencil a η J d u v = pencil a η J d v u :=
    pencil_sym a η J rd.core.hη _ ⟨d,rfl⟩ u v
  have faithful := pencil_faithful rect rd hr hz
  have pair (d : D3 a η J) (u : P3 K) : pencil a η J d u ∈ symmSpace T :=
    ok.projected_sym rd.core.hη _ (Y a η J d u).property
  have rich : Families T (pencil a η J) :=
    ⟨tri.symm_size,high,sym,pair,faithful,ok.wide rect rd hr high⟩
  have bound := (projected_growth rect rd hr (by omega)).2
  let F := (rowLinearEquiv.toLinearMap (R:=K)).domRestrict (projected a η J)
  have inj : Function.Injective F := fun _ _ e => Subtype.ext (rowLinearEquiv.injective e)
  have le : F.range ≤ symmSpace T := by
    rintro _ ⟨C,rfl⟩
    exact ok.projected_sym rd.core.hη _ C.property
  have eq := Submodule.eq_of_le_of_finrank_le le
    (by rw [LinearMap.finrank_range_of_inj inj]; exact tri.symm_size.trans (by omega))
  have same (u : P3 K) : (chartEval a η J u).range = R T u := by
    unfold R
    rw [← eq]
    ext w
    constructor
    · rintro ⟨C,rfl⟩
      refine ⟨_,⟨C,rfl⟩,?_⟩
      change rowLinearEquiv C.val u = u ᵥ* C.val
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]
    rintro ⟨_,⟨C,rfl⟩,rfl⟩
    refine ⟨C,?_⟩
    change u ᵥ* C.val = rowLinearEquiv C.val u
    rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]
  have rank (u : P3 K) (un : u ≠ 0) : finrank K (chartEval a η J u).range = 2 :=
    (congrArg (fun L : Submodule K (V K) => finrank K L) (same u)).trans (rich.two u un)
  have free (d : D3 a η J) (kill : ∀ u v, pencil a η J d u v = 0) : d = 0 := by
    apply faithful
    rw [map_zero]
    exact LinearMap.ext fun u => LinearMap.ext (kill u)
  obtain ⟨L,small,sub⟩ := fixed_rows (chartEval a η J) (pencil a η J) (Y a η J) sym
    (fun d u v => by
      change v ᵥ* (J * first a η J d u) = rowLinearEquiv (J * first a η J d u) v
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]) 2 (by decide) rank
    (by omega) free (pencil_spans a η J) (by decide)
  exact rich.fixed_impossible L small (fun u => (same u).ge.trans (sub u))

end
end Length39.Four.Chart
