module

public import Mark344

@[expose] public section

/-! A basis of a two-dimensional annihilator gives a nonzero two-by-two minor.
On the common annihilator of two independent vectors every such minor vanishes. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K : Type*} [Field K]


theorem independent_forms (u : Three K) (un : u ≠ 0) :
    ∃ f ∈ hyper u, ∃ g ∈ hyper u, f ≠ 0 ∧ g ∉ Submodule.span K {f} := by
  have d := hyper_size u un
  obtain ⟨f,hf,fn⟩ := (hyper u).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (hyper u)))
  have notsub : ¬ hyper u ≤ Submodule.span K {f} := by
    intro h
    have lo := Submodule.finrank_mono h
    rw [d,finrank_span_singleton fn] at lo
    omega
  obtain ⟨g,hg,gn⟩ := Set.not_subset.mp notsub
  exact ⟨f,hf,g,hg,fn,gn⟩

theorem separating_minor (f g : Form K) (fn : f ≠ 0) (out : g ∉ Submodule.span K {f}) :
    ∃ x y : Three K, f x * g y ≠ f y * g x := by
  have ex : ∃ x, f x ≠ 0 := by by_contra! h;exact fn (LinearMap.ext h)
  obtain ⟨x,hx⟩ := ex
  by_contra! h
  apply out
  apply Submodule.mem_span_singleton.mpr
  refine ⟨g x / f x,LinearMap.ext fun y => ?_⟩
  change g x / f x * f y = g y
  rw [div_mul_eq_mul_div,div_eq_iff hx,mul_comm _ (f y),← h x y,mul_comm]

theorem minor_zero (f g : Form K) (u v : Three K) (un : u ≠ 0)
    (out : v ∉ Submodule.span K {u}) (fu : f u = 0) (gu : g u = 0)
    (fv : f v = 0) (gv : g v = 0) (x y : Three K) :
    f x * g y = f y * g x := by
  by_cases fn : f = 0
  · simp [fn]
  let H := hyper u ⊓ hyper v
  have lt : H < hyper u := by
    obtain ⟨k,kn,hk⟩ := Submodule.exists_le_ker_of_notMem out
    refine lt_of_le_of_ne inf_le_left ?_
    intro e
    have ku : k ∈ hyper u := mem_hyper.mpr (hk (Submodule.mem_span_singleton_self _))
    exact kn (mem_hyper.mp ((show hyper u ≤ hyper v from (inf_eq_left.mp e)) ku))
  have cap := Submodule.finrank_lt_finrank_of_lt lt
  rw [hyper_size u un] at cap
  have mem : f ∈ H := ⟨mem_hyper.mpr fu,mem_hyper.mpr fv⟩
  have eq : Submodule.span K {f} = H := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
    rw [finrank_span_singleton fn]
    exact Nat.le_of_lt_succ cap
  have m : g ∈ Submodule.span K {f} := by
    rw [eq]
    exact ⟨mem_hyper.mpr gu,mem_hyper.mpr gv⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
  simp only [LinearMap.smul_apply,smul_eq_mul]
  ring

end
end Rect33.Five

#print axioms Rect33.Five.minor_zero

