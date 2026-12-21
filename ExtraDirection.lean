module

public import BlockedSpot
public import DiagonalCorrection

@[expose] public section

/-! For each projected table and input column there is a nonzero
test direction whose dual physical map lies in the combined space. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

omit [Fintype I] in
theorem intersection {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (U : Submodule K X) (E : V K →ₗ[K] X) (du : finrank K U = 20)
    (cap : finrank K ↥(U ⊔ E.range : Submodule K X) ≤ 23) : ∃ g, g ≠ 0 ∧ E g ∈ U := by
  by_contra! bad
  have inj : Function.Injective E := by
    intro x y e
    exact sub_eq_zero.mp (by_contra (fun ne => bad (x-y) ne (by rw [map_sub,e,sub_self];exact U.zero_mem)))
  have bot : (U ⊓ E.range : Submodule K X) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨mem,⟨g,rfl⟩⟩
    have z : g = 0 := by_contra (fun ne => bad g ne mem)
    rw [z,map_zero]
    exact Submodule.zero_mem _
  have d := Submodule.finrank_sup_add_finrank_inf_eq U E.range
  rw [bot,finrank_bot,du,LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at d
  omega

theorem twenty (d : finrank K (planeValues a η) = 4)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 1) :
    finrank K (combined a η) = 20 := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have zero : (probes a η).range ⊓ (diagonal K).range = (⊥ : Submodule K (Double K)) := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,⟨s,rfl⟩⟩
    rw [diagonal_disjoint (by omega : finrank K (planeValues a η) ≤ 5) v hv s h,map_zero]
    exact Submodule.zero_mem _
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K)
    (probes a η).range (diagonal K).range
  rw [zero,finrank_bot,probe_size,d,LinearMap.finrank_range_of_inj diagonal_inj,
    show finrank K (V K) = 4 by simp [V]] at eq
  exact Nat.add_right_cancel (show finrank K (combined a η) + 0 = 20+0 from eq)

def extra (a : Square K I) (η : V K) (z : I → K) (p : V K) : V K →ₗ[K] Double K :=
  (dualTest a η).comp ((LinearMap.mulLeft K z).comp
    (a.toCoefficients.alpha.comp (vecMulVecBilin K K p)))

variable {z : I → K}
theorem extra_read (hz : z ∈ atZ a η f) (p g v x : V K) (fv : f ⬝ᵥ v = 0) :
    extra a η z p g v x = ((x ᵥ* block a η z v) ⬝ᵥ p) • g := by
  change rowLinearEquiv (gammaOut a (words a η v * (z * a.toCoefficients.alpha (vecMulVec p g)))) x = _
  rw [← mul_assoc,← block_beta a η hz fv,mul_comm,gammaOut_mul,rowLinearEquiv_apply,
    vecMulLinear_apply,← vecMul_vecMul,vecMul_vecMulVec]

theorem extra_inside (prep : Prepared a η) (hr : Fintype.card I = 38)
    (d : finrank K (planeValues a η) = 4) (h : Spot a η f r b)
    (hv : finrank K (response a η r).ker ≤ 1) (hz : z ∈ atZ a η f) (p : V K) :
    ∃ g, g ≠ 0 ∧ extra a η z p g ∈ combined a η := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let E := extra a η z p
  let W := (combined a η ⊔ E.range : Submodule K (Double K))
  have sub : W ≤ (dualTest a η).range := sup_le (combined_sub prep.hη)
    (by rintro _ ⟨g,rfl⟩;exact ⟨_,rfl⟩)
  have low : W.map (readAt r b) ≤ (combined a η).map (readAt r b) := by
    rintro _ ⟨P,hp,rfl⟩
    obtain ⟨X,hX,_,⟨g,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
    have e : readAt r b (E g) = 0 := by
      change extra a η z p g r b = 0
      rw [extra_read hz _ _ _ _ h.incident,h.kill _ hz,zero_dotProduct,zero_smul]
    exact ⟨X,hX,by rw [map_add,e,add_zero]⟩
  exact intersection (K:=K) (X:=Double K) (combined a η) E (twenty d r hv)
    (estimate (K:=K) (X:=Double K) (Y:=V K) (readAt r b) W (dualTest a η).range sub
      (dual_upper prep.hη hr) h.hit ((Submodule.finrank_mono low).trans (combined_row h.rn h.full)))

end
end High39.Transfer
