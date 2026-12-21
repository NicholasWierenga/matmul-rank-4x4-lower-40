module

public import Kill344

@[expose] public section

/-! A first span of eight dimensions on ten labels cannot be lost by
removing one output row and imposing at most one further scalar condition. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable (a : Rect K I) (G : Set I) (D : Right (K:=K)) (C : Left (K:=K))

omit [Fintype I] in
theorem row_sum (B : Left (K:=K)) :
    B = ∑ j, vecMulVec (Pi.single j 1) (B j) := by
  ext i k
  simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]

omit [Fintype I] in
theorem scalar_reading {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (f : Left (K:=K) →ₗ[K] X) (non : f.range ≠ ⊥) (small : finrank K f.range ≤ 1) :
    ∃ x : Three K, ∃ g : V K, ∃ t : Left (K:=K) →ₗ[K] K,
      ∀ B, f B = t B • f (vecMulVec x g) := by
  have rank : ∃ x : Three K, ∃ g : V K, f (vecMulVec x g) ≠ 0 := by
    by_contra! h
    apply non
    apply eq_bot_iff.mpr
    rintro _ ⟨B,rfl⟩
    rw [Submodule.mem_bot,row_sum B,map_sum]
    exact Finset.sum_eq_zero fun _ _ => h _ _
  obtain ⟨x,g,hn⟩ := rank
  let y := f (vecMulVec x g)
  have eq : Submodule.span K {y} = f.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_singleton_le_iff_mem _ _ |>.mpr ⟨_,rfl⟩
    rw [finrank_span_singleton (show y ≠ 0 from hn)]
    exact small
  obtain ⟨h,hy,_⟩ := Submodule.exists_le_ker_of_notMem
    (show y ∉ (⊥ : Submodule K X) from hn)
  refine ⟨x,g,(h y)⁻¹ • h.comp f,?_⟩
  intro B
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show f B ∈ Submodule.span K {y} by rw [eq];exact ⟨_,rfl⟩)
  change f B = ((h y)⁻¹ * h (f B)) • y
  rw [← hc,map_smul,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ hy,mul_one]

theorem restoration (hr : Fintype.card I = 32) (id : C * D = 1)
    (dim : finrank K (projectBeta a G D).range ≤ 1)
    (mass : 8 + finrank K (projectBeta a G D).range ≤ G.ncard) : False := by
  by_cases h : (projectBeta a G D).range = ⊥
  · have := restore_zero a G D C hr id h
    omega
  obtain ⟨x,g,t,hx⟩ := scalar_reading (projectBeta a G D) h dim
  have hi := restore_one a G D C hr id x g t hx
  have lo := Submodule.one_le_finrank_iff.mpr h
  omega

theorem weight_mass (B : Left (K:=K)) (supp : support a B = G)
    (span : 8 ≤ finrank K (Submodule.span K (a.U '' G)))
    (van : B * D = 0) :
    8 + finrank K (projectBeta a G D).range ≤ G.ncard := by
  have hc : B ∈ a.toCoefficients.supportedTests G := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    exact by_contra fun hn => hi (supp ▸ (show i ∈ support a B from hn))
  have sub := active_le a G B hc
  rw [supp] at sub
  have high := span.trans (Submodule.finrank_mono sub)
  have zero : (weightedU a G B).comp (projectBeta a G D) = 0 := by
    rw [projectBeta,← LinearMap.comp_assoc,weighted_prod a G B hc]
    apply LinearMap.ext
    intro Y
    change B * (D * Y) = 0
    rw [← Matrix.mul_assoc,van,Matrix.zero_mul]
  have lo := composition_bound (projectBeta a G D) (weightedU a G B)
  rw [zero,LinearMap.range_zero,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,
    Set.fintypeCard_eq_ncard] at lo
  omega

end
end Rect33

#print axioms Rect33.restoration
#print axioms Rect33.weight_mass

