module

public import AlongPoint
public import OpenLine

@[expose] public section

/-! A center moving parallel to one label leaves its projected
line fixed. This controls every other active label simultaneously. -/
namespace Moving39
open MMRank Matrix Module Projection44
noncomputable section
variable {K F I : Type*} [Field K] [AddCommGroup F] [Module K F]
  [FiniteDimensional K F] [Finite I]
variable (p : V K) (q : I → V K) (A : I → F →ₗ[K] V K)

omit [FiniteDimensional K F] [Finite I] in
theorem fix_one (i : I) (nz : p ⬝ᵥ q i ≠ 0) (inj : Function.Injective (A i))
    (f : V K) (x : F) (live : A i x ≠ 0)
    (hx : ∀ j, A j x ∈ Submodule.span K {along p (q j) f})
    (t : K) (tn : t ≠ 0) (y : F) (yn : y ≠ 0)
    (hy : ∀ j, A j y ∈ Submodule.span K {along p (q j) (f+t • q i)}) :
    ∀ j, A j x ∈ Submodule.span K {along p (q i) f} := by
  have zero : A i y ≠ 0 := fun e => yn (inj (e.trans (map_zero _).symm))
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hx i)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (hy i)
  have fn : along p (q i) f ≠ 0 := fun h => live (by rw [← ha,h,smul_zero])
  rw [map_add,map_smul,along_kill _ _ nz,smul_zero,add_zero] at hb
  have bn : b ≠ 0 := fun e => zero (by rw [← hb,e,zero_smul])
  have prop : x = (a*b⁻¹) • y := by
    apply inj
    rw [map_smul,← hb,mul_smul,inv_smul_smul₀ bn,ha]
  intro j
  by_cases h : A j x = 0
  · rw [h];exact Submodule.zero_mem _
  exact equal_image p (q i) (q j) f nz t tn _ h (hx j)
    (by rw [prop,map_smul];exact Submodule.smul_mem _ _ (hy j)) fn

theorem common_lines [Infinite K] (pn : p ≠ 0) (nz : ∀ i, p ⬝ᵥ q i ≠ 0)
    (size : finrank K F = 3) (into : ∀ i, (A i).range ≤ coordinateHyperplane p)
    (active : ∀ x : F, x ≠ 0 → ∃ i, A i x ≠ 0)
    (S : Set (V K)) (openS : OpenLine K S) (ne : S.Nonempty)
    (cuts : ∀ f ∈ S, ∃ x : F, x ≠ 0 ∧ ∀ i, A i x ∈ Submodule.span K {along p (q i) f}) :
    ∃ i, Function.Injective (A i) ∧ ∃ x : F, x ≠ 0 ∧
      ∃ r : V K, r ≠ 0 ∧ ∀ j, A j x ∈ Submodule.span K {r} := by
  let H := coordinateHyperplane p
  let J := {i : I | (A i).range ≠ H}
  let L := fun i : J => (A i.val).range.comap (along p (q i.val))
  have proper (i : J) : L i ≠ ⊤ := by
    intro eq
    apply i.property
    refine le_antisymm (into _) ?_
    intro v hv
    have h : along p (q i.val) v ∈ (A i.val).range := (show v ∈ L i by rw [eq];trivial)
    rwa [along_fix _ _ hv] at h
  obtain ⟨f,hf,out⟩ := openS.avoid ne L proper
  obtain ⟨x,xn,hx⟩ := cuts f hf
  obtain ⟨i,hi⟩ := active x xn
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hx i)
  have cn : c ≠ 0 := fun e => hi (by rw [← hc,e,zero_smul])
  have eq : (A i).range = H := by
    by_contra bad
    apply out ⟨i,bad⟩
    change along p (q i) f ∈ (A i).range
    exact (Submodule.smul_mem_iff _ cn).mp ⟨x,hc.symm⟩
  have inj : Function.Injective (A i) := by
    have hH : finrank K H + 1 = 4 := hyper_dim p pn
    have dim : finrank K F = finrank K (A i).range := by
      rw [eq,size]
      exact (Nat.add_right_cancel (show finrank K H + 1 = 3 + 1 from hH)).symm
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr
      (LinearMap.range_eq_top.mp (A i).range_rangeRestrict)
    exact fun _ _ e => hi (Subtype.ext e)
  obtain ⟨t,tn,good⟩ := openS.line f hf (q i)
  obtain ⟨y,yn,hy⟩ := cuts _ good
  exact ⟨i,inj,x,xn,along p (q i) f,fun h => hi (by rw [← hc,h,smul_zero]),
    fix_one p q A i (nz i) inj f x hi hx t tn y yn hy⟩

end
end Moving39
