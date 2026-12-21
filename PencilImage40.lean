module

public import LiveSelection40

@[expose] public section

/-! An injective pencil has no nonzero vector in almost every image. Rank semicontinuity supplies the missing parameters. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {Y : Type*} [AddCommGroup Y] [Module K Y]

omit [Fintype I] in
theorem end_member [Infinite K] (A B : X →ₗ[K] Y) (inj : Function.Injective B)
    (y : Y) (fin : Set.Finite {c : K | y ∉ (A + c • B).range}) : y ∈ B.range := by
  by_contra out
  let F := B.coprod ((LinearMap.id : K →ₗ[K] K).smulRight y)
  let G := A.comp (LinearMap.fst K X K)
  have fi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,c⟩ h
    change B x + c • y = 0 at h
    have zero : c = 0 := by
      by_contra nz
      exact out ((Submodule.smul_mem_iff B.range nz).mp
        (by rw [eq_neg_of_add_eq_zero_right h];exact B.range.neg_mem ⟨_,rfl⟩))
    rw [zero,zero_smul,add_zero] at h
    exact Prod.ext (inj (h.trans (map_zero _).symm)) zero
  obtain ⟨t,ht⟩ := (((Rank38.finite_drop F G).union
    (fin.preimage (neg_injective : Function.Injective (fun x : K => -x)).injOn)).insert 0).exists_notMem
  have tn : t ≠ 0 := fun e => ht (Or.inl e)
  have ij := inj_from_rank F (G - t • F) fi (le_of_not_gt fun h => ht (Or.inr (Or.inl h)))
  obtain ⟨x,hx⟩ := (show y ∈ (A + (-t) • B).range from by_contra
    (fun h => ht (Or.inr (Or.inr h))))
  have ez : A x - t • B x = y := by
    rwa [LinearMap.add_apply,LinearMap.smul_apply,neg_smul,← sub_eq_add_neg] at hx
  have z : (G - t • F) (x,t⁻¹) = 0 := by
    change A x - t • (B x + t⁻¹ • y) = 0
    rw [smul_add,smul_inv_smul₀ tn,← sub_sub,ez,sub_self]
  exact (inv_ne_zero tn) (congrArg Prod.snd (ij (z.trans (map_zero _).symm)))

omit [Fintype I] in
theorem no_common_generic [IsAlgClosed K] (A B : X →ₗ[K] Y)
    (bi : Function.Injective B) (inj : ∀ c : K, Function.Injective (A - c • B))
    (y : Y) (fin : Set.Finite {c : K | y ∉ (A + c • B).range}) : y = 0 := by
  apply High39.Planes.no_common A B bi inj y (end_member A B bi y fin)
  intro c
  apply end_member B _ (inj c) y
  have inj' : Function.Injective (fun t : K => t⁻¹ - c) := fun _ _ e =>
    inv_injective (sub_left_inj.mp e)
  apply ((fin.preimage inj'.injOn).insert 0).subset
  intro t bad
  by_cases z : t = 0
  · exact Or.inl z
  right
  intro h
  apply bad
  have eq : B + t • (A - c • B) = t • (A + (t⁻¹ - c) • B) := by
    rw [sub_smul,smul_add,smul_sub,smul_sub,smul_inv_smul₀ z]
    abel
  obtain ⟨x,hx⟩ := (show y ∈ (A + (t⁻¹ - c) • B).range from h)
  rw [eq]
  exact ⟨t⁻¹ • x,by rw [LinearMap.smul_apply,map_smul,smul_inv_smul₀ z,hx]⟩

end

end
end Length39.Four
