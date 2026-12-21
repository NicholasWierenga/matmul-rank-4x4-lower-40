module

public import Rank37

@[expose] public section

/-! Nonsingular two-direction families and the single row-reciprocity
constraint satisfied by the first conductor. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section
variable {K : Type*} [Field K]

def NoPairZero (G : Submodule K (V K × V K)) : Prop :=
  ∀ p : G, ∀ c d : K, (c ≠ 0 ∨ d ≠ 0) → c • p.val.1 + d • p.val.2 = 0 → p = 0

variable (G : Submodule K (V K × V K))

theorem first_inj (h : NoPairZero G) {x y : G} (he : x.val.1 = y.val.1) : x = y := by
  apply sub_eq_zero.mp
  apply h (x-y) 1 0 (Or.inl one_ne_zero)
  simpa only [one_smul,zero_smul,add_zero,Submodule.coe_sub,Prod.fst_sub,sub_eq_zero] using he

theorem pair_strict [IsAlgClosed K] (h : NoPairZero G)
    (F : Submodule K (V K)) (hf : 0 < finrank K F)
    (h1 : ∀ x : G, x.val.1 ∈ F) (h2 : ∀ x : G, x.val.2 ∈ F) :
    finrank K G < finrank K F := by
  let r : G →ₗ[K] F :=
    ((LinearMap.fst K (V K) (V K)).comp G.subtype).codRestrict F h1
  let s : G →ₗ[K] F :=
    ((LinearMap.snd K (V K) (V K)).comp G.subtype).codRestrict F h2
  have hi : Function.Injective r := fun _ _ he => first_inj G h (congrArg Subtype.val he)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  apply lt_of_le_of_ne hle
  intro heq
  let B : (Fin 2 → K) →ₗ[K] G →ₗ[K] F :=
    (LinearMap.proj 0).smulRight r + (LinearMap.proj 1).smulRight s
  have nz : ∀ x t, B.flip x t = 0 → x = 0 ∨ t = 0 := by
    intro x t hz
    by_cases ht : t 0 ≠ 0 ∨ t 1 ≠ 0
    · exact Or.inl (h x _ _ ht (congrArg Subtype.val hz))
    · push Not at ht
      exact Or.inr (by funext i; fin_cases i; exact ht.1; exact ht.2)
  let : Nontrivial G := Module.nontrivial_of_finrank_pos (heq.symm ▸ hf)
  have hb := finrank_right_le_one_of_nonsingular_bilinear heq B.flip nz
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb
  contradiction

theorem pair_dim [IsAlgClosed K] (h : NoPairZero G) : finrank K G ≤ 3 := by
  have hb := pair_strict G h ⊤ (by rw [finrank_top]; simp [V]) (fun _ => trivial) (fun _ => trivial)
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hb
  exact Nat.le_of_lt_succ hb

theorem pair_spans [IsAlgClosed K] (h : NoPairZero G) (hg : finrank K G = 3)
    (p : V K) (h1 : ∀ z : G, p ⬝ᵥ z.val.1 = 0) (h2 : ∀ z : G, p ⬝ᵥ z.val.2 = 0) :
    p = 0 := by
  by_contra hn
  have hd : finrank K (coordinateHyperplane p) = 3 :=
    Nat.add_right_cancel (show finrank K (coordinateHyperplane p) + 1 = 3 + 1 from hyper_dim p hn)
  have hb := pair_strict G h (coordinateHyperplane p) (by rw [hd]; decide) h1 h2
  rw [hg,hd] at hb
  exact (lt_irrefl 3) hb

def skew (x y : V K) : (V K →ₗ[K] G) →ₗ[K] V K :=
  (LinearMap.snd K (V K) (V K)).comp (G.subtype.comp (LinearMap.applyₗ x)) -
    (LinearMap.fst K (V K) (V K)).comp (G.subtype.comp (LinearMap.applyₗ y))

theorem skew_bound (h : NoPairZero G) (x y : V K) (hy : y ∉ Submodule.span K {x}) :
    finrank K (skew G x y).ker ≤ 3 * finrank K G := by
  obtain ⟨φ,hφ,hx⟩ := Submodule.exists_le_ker_of_notMem hy
  have hz : φ x = 0 := hx (Submodule.subset_span (Set.mem_singleton x))
  let f : G →ₗ[K] V K := (LinearMap.fst K (V K) (V K)).comp G.subtype
  have inj : Function.Injective f := fun _ _ he => first_inj G h he
  have sub : f.range ≤ (skew G x y).range := by
    rintro _ ⟨z,rfl⟩
    refine ⟨φ.smulRight (-(φ y)⁻¹ • z),?_⟩
    change (φ x • -(φ y)⁻¹ • z).val.2 - (φ y • -(φ y)⁻¹ • z).val.1 = z.val.1
    rw [hz,zero_smul,smul_smul,mul_neg,mul_inv_cancel₀ hφ,neg_smul,one_smul]
    simp
  have hb := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at hb
  have ht := LinearMap.finrank_range_add_finrank_ker (K := K) (V := V K →ₗ[K] G)
    (V₂ := V K) (skew G x y)
  rw [Module.finrank_linearMap,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
  omega

end
end Rank38
