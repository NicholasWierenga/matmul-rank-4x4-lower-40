module

public import ChartPencil

@[expose] public section

/-! Keeping the normalizing word while moving the projection.
An identity for all but finitely many projected second conductors
specializes to the initial one when the two dimensions sum to eight. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (x : V K) (q : P3 K)

omit [Fintype I] in
theorem pencil_row (t : K) (v : P3 K) :
    v ᵥ* (vecMulVec q x - t • J) = (v ⬝ᵥ q) • x - t • (v ᵥ* J) := by
  rw [Matrix.vecMul_sub,Matrix.vecMul_smul,vecMul_vecMulVec]

omit [Fintype I] in
theorem pencil_inj (hi : Function.Injective J.vecMulLinear) (hx : x ∉ J.vecMulLinear.range)
    (t : K) (nt : t ≠ 0) : Function.Injective (vecMulVec q x - t • J).vecMulLinear := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change v ᵥ* (vecMulVec q x - t • J) = 0 at hv
  rw [pencil_row,sub_eq_zero] at hv
  have z : v ⬝ᵥ q = 0 := by
    by_contra h
    apply hx
    apply (Submodule.smul_mem_iff _ h).mp
    rw [hv]
    exact Submodule.smul_mem _ _ ⟨v,rfl⟩
  rw [z,zero_smul] at hv
  exact hi (((smul_eq_zero.mp hv.symm).resolve_left nt).trans (map_zero _).symm)

theorem pencil_one (u₀ : P3 K) (h₀ : word a η J u₀ = 1) (hq : u₀ ⬝ᵥ q = 0)
    (t : K) (nt : t ≠ 0) : (1 : I → K) ∈ M3 a η (vecMulVec q x - t • J) := by
  have e : word a η (vecMulVec q x - t • J) u₀ = (-t) • (1 : I → K) := by
    rw [word_spec,pencil_row,hq,zero_smul,zero_sub,← neg_smul,vecMulVec_smul,map_smul,
      ← word_spec,h₀]
  exact ⟨(-t)⁻¹ • u₀,by rw [map_smul,e,inv_smul_smul₀ (neg_ne_zero.mpr nt)]⟩

def secondRead (r : V K) (u : P3 K) : Chart K →ₗ[K] (I → K) →ₗ[K] V K where
  toFun J := (vecMulBilin K K r).comp
    (a.toCoefficients.beta.leftInverse.comp (LinearMap.mulLeft K (word a η J u)))
  map_add' := by
    intro J B
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,LinearMap.add_apply,word_add,
      LinearMap.mulLeft_apply,add_mul,map_add]
  map_smul' := by
    intro c J
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,word_smul,
      LinearMap.mulLeft_apply,smul_mul_assoc,map_smul,RingHom.id_apply]

theorem secondRead_apply (r : V K) (u : P3 K) (z : Z3 a η J) :
    secondRead a η r u J z.val = r ᵥ* second a η J z u := by
  change r ᵥ* a.toCoefficients.beta.leftInverse (word a η J u*z.val) = _
  rw [← beta_second,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

theorem move_second [Infinite K] (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (hd : finrank K (D3 a η J) = 5)
    (hz : finrank K (Z3 a η J) = 3) (star : M3 a η J * Rank344.D a η = Rank344.E a η)
    (hx : x ∉ J.vecMulLinear.range) (u₀ : P3 K) (h₀ : word a η J u₀ = 1)
    (hq : u₀ ⬝ᵥ q = 0) (r : V K) (u : P3 K)
    (extra : ∀ t : K, t ≠ 0 →
      M3 a η (vecMulVec q x - t • J) * Rank344.D a η = Rank344.E a η →
      ∀ z, r ᵥ* second a η (vecMulVec q x - t • J) z u = 0) :
    ∀ z, r ᵥ* second a η J z u = 0 := by
  let B := vecMulVec q x
  let S := insert (0 : K) {t | M3 a η (B-t • J) * Rank344.D a η ≠ Rank344.E a η}
  let A := constraint a η (B0 a η)
  let D := constraint a η a.toCoefficients.gamma.range
  let P := secondRead a η r u
  have goal : (A J).ker ≤ (P J).ker := by
    apply specialize_kernel (A J) (A B) (D J) (D B) (P J) (P B) S
      ((star_exception a η J B star).insert 0)
    · intro t ht
      have nt : t ≠ 0 := fun e => ht (Or.inl e)
      have h := (budget a η (B-t • J) fr.hη
        (pencil_inj J x q (rows_inj J R fr.hR) hx t nt)
        (pencil_one a η J x q u₀ h₀ hq t nt) fr.hnz).1
      rw [hr] at h
      rw [show A B - t • A J = A (B-t • J) from by rw [map_sub,map_smul],
        show D B - t • D J = D (B-t • J) from by rw [map_sub,map_smul]]
      unfold A D
      rw [constraint_ker,constraint_ker,constraint_ker,constraint_ker]
      change finrank K (Z3 a η J) + finrank K (D3 a η J) ≤
        finrank K (Z3 a η (B-t • J)) + finrank K (D3 a η (B-t • J))
      omega
    · intro t ht
      have nt : t ≠ 0 := fun e => ht (Or.inl e)
      have he : M3 a η (B-t • J) * Rank344.D a η = Rank344.E a η :=
        by_contra (fun e => ht (Or.inr e))
      rw [show A B - t • A J = A (B-t • J) from by rw [map_sub,map_smul],
        show P B - t • P J = P (B-t • J) from by rw [map_sub,map_smul]]
      unfold A
      rw [constraint_ker]
      intro z hz
      apply LinearMap.mem_ker.mpr
      exact (secondRead_apply a η _ r u ⟨z,hz⟩).trans (extra t nt he _)
  intro z
  rw [← secondRead_apply]
  have z0 : z.val ∈ (A J).ker := by unfold A; rw [constraint_ker]; exact z.property
  exact goal z0

end
end Square39
