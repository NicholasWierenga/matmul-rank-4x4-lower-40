module

public import InactiveCount

@[expose] public section

/-! Thinness supplies a restricted middle coefficient of rank at
least two on every plane of the middle hyperplane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

omit [Fintype I] in
theorem choose_two {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (L : Submodule K X) (d : 2 ≤ finrank K L) :
    ∃ W : Submodule K X, W ≤ L ∧ finrank K W = 2 := by
  have ne : L ≠ ⊥ := fun e => by rw [e,finrank_bot] at d;contradiction
  obtain ⟨x,hx,xn⟩ := L.ne_bot_iff.mp ne
  have bad : ¬ L ≤ Submodule.span K {x} := by
    intro h
    have t := d.trans (Submodule.finrank_mono h)
    rw [finrank_span_singleton xn] at t
    contradiction
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp bad
  exact ⟨Submodule.span K {x} ⊔ Submodule.span K {y},
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy),
    by rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton xn]⟩

theorem thin_select (thin : Thin a η) (L : Submodule K (coordinateHyperplane η))
    (d : 2 ≤ finrank K L) : ∃ i, 2 ≤ finrank K (L.map (middle a η i)) := by
  let F := coordinateHyperplane η
  obtain ⟨W,sub,dim⟩ := choose_two (K:=K) (X:=F) L d
  by_contra! small
  apply thin (W.map F.subtype) (by rw [Submodule.finrank_map_subtype_eq];exact dim)
    (by rintro _ ⟨x,_,rfl⟩;exact x.property)
  intro i he
  let P := (middle a η i).domRestrict W
  have inj : Function.Injective P := by
    intro x y xy
    have m : (x.val.val - y.val.val) ∈ W.map F.subtype ⊓ rowKernel a i := by
      refine ⟨⟨x.val - y.val,W.sub_mem x.property y.property,rfl⟩,?_⟩
      change (a.V i).vecMulLinear (x.val.val - y.val.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr xy
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (he.le m)))
  have inc : P.range ≤ L.map (middle a η i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,sub x.property,rfl⟩
  have lo := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj,dim] at lo
  exact (small i).not_ge lo

end
end Five39
