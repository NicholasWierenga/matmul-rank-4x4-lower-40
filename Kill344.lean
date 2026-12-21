module

public import Slice344

@[expose] public section

/-! Deleting a row of the second input and restoring one rank-one correction. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical

abbrev Left := Matrix (Fin 3) (Fin 4) K
abbrev Right := Matrix (Fin 4) (Fin 3) K
abbrev Out := Matrix (Fin 3) (Fin 3) K

variable (a : Rect K I) (G : Set I) (D : Right (K:=K)) (C : Left (K:=K))

theorem outside (F : Left (K:=K) →ₗ[K] M4 K)
    (h : ∀ B i, i ∈ G → a.toCoefficients.beta (F B) i = 0)
    (B : Left (K:=K)) (A : Right (K:=K)) :
    C * (F B * A) = ∑ i : ↥(Gᶜ), (a.toCoefficients.beta (F B) i.val *
      a.toCoefficients.alpha A i.val) • (C * a.W i.val) := by
  rw [a.exact_formula,Coefficients.evaluate,Matrix.mul_sum]
  apply Finset.sum_congr_set (Gᶜ)
  · intro i _
    rw [Matrix.mul_smul,mul_comm]
    rfl
  intro i hi
  change C * ((a.toCoefficients.alpha A i * a.toCoefficients.beta (F B) i) • a.W i) = 0
  rw [h B i (by simpa using hi),mul_zero,zero_smul,Matrix.mul_zero]

def projectBeta : Left (K:=K) →ₗ[K] (G → K) :=
  (restrictedBeta a G).comp (mulLeftLinearMap (Fin 4) K D)

theorem restore_zero (hr : Fintype.card I = 32) (id : C * D = 1)
    (zero : (projectBeta a G D).range = ⊥) : G.ncard ≤ 5 := by
  let F := mulLeftLinearMap (Fin 4) K D
  have h (B : Left (K:=K)) (i : I) (hi : i ∈ G) : a.toCoefficients.beta (F B) i = 0 := by
    have hz : projectBeta a G D B ∈ (projectBeta a G D).range := ⟨B,rfl⟩
    rw [zero,Submodule.mem_bot] at hz
    exact congrFun hz ⟨i,hi⟩
  obtain ⟨b⟩ := Rank344.from_linear_forms
    (fun i : ↥(Gᶜ) => (LinearMap.proj i.val).comp (a.toCoefficients.beta.comp F))
    (fun i => (LinearMap.proj i.val).comp a.toCoefficients.alpha)
    (fun i => C * a.W i.val) (by
      intro B A
      have e := outside a G C F h B A
      rw [← Matrix.mul_assoc,show F B = D * B from rfl,← Matrix.mul_assoc,id,Matrix.one_mul] at e
      exact e)
  have low := Rank334.lower334_27 b.rotate.rotate
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at hc
  rw [Set.fintypeCard_eq_ncard] at low
  omega

theorem sum_row (x : Three K) (g : V K) (A : Right (K:=K)) (t : K) :
    t • (vecMulVec x g * A) =
      ∑ j : Fin 3, (t * (g ᵥ* A) j) • vecMulVec x (Pi.single j 1) := by
  rw [vecMulVec_mul]
  ext i k
  simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  ring

theorem restore_one (hr : Fintype.card I = 32) (id : C * D = 1)
    (x : Three K) (g : V K) (t : Left (K:=K) →ₗ[K] K)
    (zero : ∀ B, projectBeta a G D B = t B • projectBeta a G D (vecMulVec x g)) :
    G.ncard ≤ 8 := by
  let F := (mulLeftLinearMap (Fin 4) K D).comp
    (LinearMap.id - t.smulRight (vecMulVec x g))
  have h (B : Left (K:=K)) (i : I) (hi : i ∈ G) : a.toCoefficients.beta (F B) i = 0 := by
    have hz : projectBeta a G D (B - t B • vecMulVec x g) = 0 := by
      rw [map_sub,map_smul,zero B,sub_self]
    exact congrFun hz ⟨i,hi⟩
  let l := Sum.elim
    (fun i : ↥(Gᶜ) => (LinearMap.proj i.val).comp (a.toCoefficients.beta.comp F))
    (fun _ : Fin 3 => t)
  let r := Sum.elim
    (fun i : ↥(Gᶜ) => (LinearMap.proj i.val).comp a.toCoefficients.alpha)
    (fun j : Fin 3 => (LinearMap.proj j).comp
      ((LinearMap.applyₗ g).comp rowLinearEquiv.toLinearMap))
  let w := Sum.elim (fun i : ↥(Gᶜ) => C * a.W i.val)
    (fun j : Fin 3 => vecMulVec x (Pi.single j 1))
  obtain ⟨b⟩ := Rank344.from_linear_forms l r w (by
    intro B A
    rw [Fintype.sum_sum_type]
    have e := outside a G C F h B A
    rw [← Matrix.mul_assoc,show F B = D * (B - t B • vecMulVec x g) from rfl,
      ← Matrix.mul_assoc,id,Matrix.one_mul,Matrix.sub_mul,Matrix.smul_mul] at e
    rw [sub_eq_iff_eq_add.mp e,sum_row]
    congr 1
    simp [l,r,w,rowLinearEquiv_apply])
  have low := Rank334.lower334_27 b.rotate.rotate
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,hr] at hc
  rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,Fintype.card_fin] at low
  omega

end
end Rect33

#print axioms Rect33.restore_zero
#print axioms Rect33.restore_one

