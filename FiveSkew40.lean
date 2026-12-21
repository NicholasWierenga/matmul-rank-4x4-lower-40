module

public import FiveRowSpace40
public import PairedTest39

@[expose] public section

/-! A dependent row pair contributes three simple maps to the
skew kernel. The support estimate limits their intersection with
the simultaneous readings. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

section
variable (D : Submodule K (V K × V K))
variable (U : Submodule K (V K →ₗ[K] D)) (k : ℕ)

theorem dependent (p : D) (pn : p ≠ 0)
    (mem : p.val ∈ (Submodule.span K {b}).prod (Submodule.span K {b})) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ s • p.val.1 + t • p.val.2 = 0 := by
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp mem.1
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp mem.2
  refine ⟨t,-s,?_,?_⟩
  · by_contra! no
    have z := neg_eq_zero.mp no.2
    apply pn
    apply Subtype.ext
    rw [z,zero_smul] at hs
    rw [no.1,zero_smul] at ht
    exact Prod.ext hs.symm ht.symm
  rw [← hs,← ht,neg_smul,smul_comm t s,add_neg_cancel]

set_option maxHeartbeats 500000 in
theorem line_in_pair [IsAlgClosed K] (bn : b ≠ 0)
    (reg : RegularMod (Submodule.span K {b}) D)
    (xn : x ≠ 0) (out : y ∉ Submodule.span K {x})
    (sub : U ≤ (skew D x y).ker)
    (enough : 5 + k < finrank K U)
    (few : ∀ p : D, p ≠ 0 → ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) → s • p.val.1 + t • p.val.2 = 0 →
      finrank K (U.comap (simpleRows p)) ≤ k) :
    (Submodule.span K {b}).prod (Submodule.span K {b}) ≤ D := by
  let B := Submodule.span K {b}
  let E := B.prod B
  have dB : finrank K B = 1 := finrank_span_singleton bn
  have dE : finrank K E ≤ 2 := by
    exact (Length39.Joint.square_cap B).trans (by rw [dB])
  by_contra bad
  have le : finrank K ↥(D ⊓ E : Submodule K (V K × V K)) ≤ 1 := by
    have lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (show D ⊓ E ≤ E from inf_le_right) (fun h => bad (h.trans inf_le_left)))
    omega
  have h := pair_size_mod D bn reg xn out
  have small := h.1
  let H := (skew D x y).ker
  have dim : finrank K H + finrank K (skew D x y).range = 4 * finrank K D := by
    rw [Nat.add_comm]
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K →ₗ[K] D)
      (V₂:=V K) (skew D x y)
    rw [Module.finrank_linearMap,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at eq
    exact eq
  have lo : finrank K U ≤ finrank K H := Submodule.finrank_mono sub
  have two : 2 ≤ finrank K D := by omega
  have wide := h.2 le two
  change finrank K D ≤ 2 + finrank K ↥(D ⊓ E : Submodule K (V K × V K)) at small
  have pos : 1 ≤ finrank K ↥(D ⊓ E : Submodule K (V K × V K)) := by omega
  obtain ⟨a,ha,an⟩ := (D ⊓ E).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  let p : D := ⟨a,ha.1⟩
  have pn : p ≠ 0 := fun e => an (congrArg Subtype.val e)
  obtain ⟨s,t,nz,eq⟩ := dependent D p pn ha.2
  have nz' : s • x + t • y ≠ 0 := by
    intro e
    by_cases tn : t = 0
    · rw [tn,zero_smul,add_zero] at e
      exact (smul_ne_zero (nz.resolve_right (not_not.mpr tn)) xn) e
    apply out
    apply (Submodule.smul_mem_iff _ tn).mp
    rw [eq_neg_of_add_eq_zero_right e]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  let X := coordinateHyperplane (s • x + t • y)
  let F := X.map (simpleRows p)
  have size : finrank K F = 3 := by
    rw [show F = X.map (simpleRows p) from rfl,
      ← (Submodule.equivMapOfInjective _ (simple_injective p pn) _).finrank_eq]
    exact Nat.add_right_cancel (hyper_dim _ nz')
  have inside : F ≤ H := skew_mem p x y s t nz eq
  have sup : finrank K ↥(F ⊔ U : Submodule K (V K →ₗ[K] D)) ≤ finrank K H :=
    Submodule.finrank_mono (sup_le inside sub)
  have meet : F ⊓ U ≤ (U.comap (simpleRows p)).map (simpleRows p) := by
    rintro _ ⟨⟨r,_,rfl⟩,hr⟩
    exact ⟨r,hr,rfl⟩
  have low := (Submodule.finrank_mono meet).trans
    ((Submodule.finrank_map_le _ _).trans (few p pn s t nz eq))
  have count := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=V K →ₗ[K] D) F U
  omega

end

end
end Length39.FiveFour

#print axioms Length39.FiveFour.line_in_pair
