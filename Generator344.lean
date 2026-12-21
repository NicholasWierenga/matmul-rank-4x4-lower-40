module

public import WBudget344

@[expose] public section

/-! The generators through any drop are independent, and each is a reading
plus a diagonal map. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem generator (a : Rect K I) (η : V K) (i : I) (v : Three K) (x : V K) :
    dualTest a η (Pi.single i 1) v x = labelForm a η i v • output a i x := by
  have e : gammaOut a (rectWord a η v * Pi.single i 1) = rectWord a η v i • a.W i := by
    simp [gammaOut,Fintype.linearCombination_apply,Pi.single_apply]
  have h : dualTest a η (Pi.single i 1) v =
      rowLinearEquiv (gammaOut a (rectWord a η v * Pi.single i 1)) := rfl
  rw [h,e,map_smul,LinearMap.smul_apply,rowLinearEquiv_apply,label_eval]

theorem saturated (hr : Fintype.card I = 32) (n : Normal a η)
    (full : finrank K (dualTest a η).range = 20) :
    rectB a η = (dualTest a η).ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨B,hB,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    have h : η ⬝ᵥ (x ᵥ* B) = 0 := (mem_matricesInto _ _).mp hB ⟨x,rfl⟩
    rw [from_beta,dotProduct_mulVec,dotProduct_comm,h,zero_smul]
    rfl
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [full,Module.finrank_fintype_fun_eq_card,hr] at d
  rw [rectB_size a η n.nonzero]
  omega

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)
    (five : finrank K (planeValues a η) = 5)
include hr n z safe five

theorem gap_drop {u : Three K} (d : Five.Drop (normalizedRead a η) u) :
    finrank K (a.toCoefficients.supportedTests (missing a η u)) = 1 ∧
    ∀ i ∈ missing a η u, ∃ R s,
      Five.Reading (normalizedRead a η) (labelForm a η i) (output a i) R s := by
  have rank := Five.rank_three (cap_read n z) d
  have eq := five_full hr n z safe five
  have gap := gap_bound hr n z u d.1
  have cap := one_off a η hr n z safe u d.1 (missing a η u) (fun _ h => h)
  refine ⟨by omega,?_⟩
  intro i hi
  have zero : dualTest a η (Pi.single i 1) u = 0 := by
    apply LinearMap.ext
    intro x
    rw [generator,label_eval,show rectWord a η u i = 0 from hi,zero_smul]
    rfl
  have h := exact_gap hr n z u d.1 (by omega) _ ⟨_,rfl⟩ zero
  obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,he⟩ := Submodule.mem_sup.mp h
  refine ⟨R,dotProductBilin K K s,?_⟩
  intro v x
  rw [← generator,← he]
  rfl

theorem unique_generator {u : Three K} (un : u ≠ 0) (i j : I)
    (hi : i ∈ missing a η u) (hj : j ∈ missing a η u)
    (same : labelForm a η i = labelForm a η j)
    (c : K) (e : output a i = c • output a j) : i = j := by
  by_contra diff
  let y : I → K := Pi.single i 1 - c • Pi.single j 1
  have z₀ : y ∈ (dualTest a η).ker := by
    unfold y
    rw [LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    rw [generator,same,e,LinearMap.smul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,generator,smul_comm]
  rw [← saturated hr n (five_full hr n z safe five)] at z₀
  have mn : rectWord a η u ≠ 0 := fun h =>
    un (rectWord_inj a η n.nonzero (h.trans (map_zero _).symm))
  have killed : rectWord a η u * y = 0 := by
    funext k
    by_cases a₁ : k = i
    · subst k;rw [Pi.mul_apply,show rectWord a η u i = 0 from hi,zero_mul];rfl
    by_cases a₂ : k = j
    · subst k;rw [Pi.mul_apply,show rectWord a η u j = 0 from hj,zero_mul];rfl
    simp [y,a₁,a₂]
  have yz := (n.nz _ ⟨_,(hyperplaneInput η u).property,rfl⟩ _ z₀ killed).resolve_left mn
  simpa [y,diff] using congrFun yz i

end
end Rect33

#print axioms Rect33.gap_drop
#print axioms Rect33.unique_generator

