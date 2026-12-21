module

public import AffineCharts40

@[expose] public section

/-! Scalar functions regular on every chart have finite image.
Clear powers independently on the finitely many coordinates, then
multiply by a high homogeneous piece and take eigenvalues. -/
namespace Length39.Charts
open Module
open scoped Pointwise
noncomputable section
variable {K X I : Type*} [Field K]

theorem prod_power {J : Type*} (A : Submodule K (X → K)) (s : Finset J)
    (f : J → X → K) (mem : ∀ j, f j ∈ A) :
    (∏ j ∈ s, f j) ∈ A^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert a s h ih =>
    rw [Finset.prod_insert h,Finset.card_insert_of_notMem h,pow_succ']
    exact Submodule.mul_mem_mul (mem a) ih

theorem power_stable [Fintype I] (m : I → X → K) (g : X → K)
    (n : I → ℕ) (low : ∀ i, m i ^ n i * g ∈ (Submodule.span K (Set.range m))^(n i)) :
    ∃ N : ℕ, ∀ f ∈ (Submodule.span K (Set.range m))^N, f*g ∈ (Submodule.span K (Set.range m))^N := by
  classical
  let A := Submodule.span K (Set.range m)
  let N := (∑ i, n i) + 1
  refine ⟨N,?_⟩
  have stable : A^N ≤ (A^N).comap (LinearMap.mulRight K g) := by
    conv_lhs => unfold A;rw [Submodule.span_pow]
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨u,hu,rfl⟩ := Set.mem_pow_iff_prod.mp hf
    choose k hk using hu
    let S (i : I) := Finset.univ.filter (fun t => k t = i)
    have cnt : ∑ i, (S i).card = N := by
      simpa [S] using Finset.sum_fiberwise Finset.univ k (fun _ => (1 : ℕ))
    have some : ∃ i, n i ≤ (S i).card := by
      by_contra! tiny
      have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (tiny i).le)
      rw [cnt] at e
      exact Nat.not_succ_le_self _ e
    obtain ⟨i,hi⟩ := some
    obtain ⟨s,sub,sz⟩ := Finset.exists_subset_card_eq hi
    have eq : ∏ t ∈ s, u t = m i ^ n i := by
      rw [← sz,← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro t ht
      exact (hk t).symm.trans (congrArg m (Finset.mem_filter.mp (sub ht)).2)
    have rest := prod_power A (Finset.univ \ s) u (fun t => Submodule.subset_span ⟨_,hk t⟩)
    have d : (Finset.univ \ s : Finset (Fin N)).card + n i = N := by
      rw [← sz,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
        Finset.card_univ,Fintype.card_fin]
    change (∏ t, u t)*g ∈ A^N
    have h := Submodule.mul_mem_mul rest (low i)
    change (∏ t ∈ Finset.univ \ s, u t) * (m i ^ n i * g) ∈ A^_ * A^_ at h
    rwa [← pow_add,d,← mul_assoc,← eq,Finset.prod_sdiff (Finset.subset_univ _)] at h
  exact fun _ hf => stable hf

theorem finite [Finite I] (m : I → X → K) (g : X → K)
    (live : ∀ x, ∃ i, m i x ≠ 0)
    (reg : ∀ i, (fun x : Patch (m i) => g x.val) ∈ chart K m (m i)) :
    (Set.range g).Finite := by
  let _ := Fintype.ofFinite I
  choose n low using fun i => clear m (m i) (Submodule.subset_span (Set.mem_range_self i)) g (reg i)
  obtain ⟨N,stable⟩ := power_stable m g n low
  let A := Submodule.span K (Set.range m)
  let _ : FiniteDimensional K (A^N : Submodule K (X → K)) :=
    Module.Finite.of_fg ((Submodule.fg_span (Set.finite_range m)).pow N)
  apply High39.finite_multiplier (A^N) _ g stable
  intro x
  obtain ⟨i,hi⟩ := live x
  refine ⟨m i ^ N,Submodule.pow_mem_pow A (Submodule.subset_span (Set.mem_range_self i)) N,?_⟩
  rw [Pi.pow_apply]
  exact pow_ne_zero _ hi

end
end Length39.Charts
#print axioms Length39.Charts.finite
