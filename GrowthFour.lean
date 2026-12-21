module

public import AfterThree

@[expose] public section

/-! Every basis direction can serve as the distinguished direction
in the three-equation count. This improves the conductor bound by one. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M : Submodule K (I → K)}
variable (D : FourLabels M) (B : Submodule K (I → K))

omit [Fintype I] in
def reorder (σ : Equiv.Perm (Fin 4)) : FourLabels M where
  w j := D.w (σ j)
  i j := D.i (σ j)
  mem j := D.mem _
  eval j k := by simp only [D.eval,σ.injective.eq_iff]
  sum := by
    have e := Equiv.sum_comp σ D.w
    simp only [Fin.sum_univ_four,D.sum] at e
    exact e
  span := by
    intro m hm
    obtain ⟨a,b,c,d,h⟩ := D.span m hm
    let r : Fin 4 → K := ![a,b,c,d]
    have e := Equiv.sum_comp σ (fun j => r j • D.w j)
    refine ⟨r (σ 0),r (σ 1),r (σ 2),r (σ 3),?_⟩
    simp only [Fin.sum_univ_four] at e
    exact h.trans e.symm

private theorem four_numbers {p q r s t u v w : ℕ}
    (hp : 9 ≤ p) (hq : q ≤ 4) (pair : r+q=p) (sum : s+t = u+(u+u))
    (pr : r ≤ t) (hid : u ≤ s) (dp : v = 12) (cap : v ≤ w) (bound : w+u=15) :
    w ≤ v := by omega

theorem saturate_one (one : (1 : I → K) ∈ M) (live : ∀ i, active B i)
    (nz : ∀ x ∈ M, ∀ y ∈ B, x*y = 0 → x = 0 ∨ y = 0)
    (db : finrank K B = 12) (dim : finrank K (M*B) = 15)
    (low : finrank K (conductor B M) ≤ 4) :
    (M*B).map (LinearMap.mulLeft K (D.w 0)) = part D B := by
  have d1 := partial_dim D B live dim db
  have d2 := (exact_bound D B).trans low
  have pair := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=partials D B)
    (V₂:=Triple (hidden D B)) (errors D B)
  have rel := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=Triple (hidden D B))
    (V₂:=I → K) (relation D B)
  have tripleDim : finrank K (Triple (hidden D B)) =
      finrank K (hidden D B) + (finrank K (hidden D B) + finrank K (hidden D B)) := by
    unfold Triple
    rw [Module.finrank_prod,Module.finrank_prod]
  have pr := Submodule.finrank_mono (syzygy D B)
  have hidden_le := Submodule.finrank_mono (hidden_sub D B)
  have dp := part_dim D B db nz
  have sub : part D B ≤ (M*B).map (LinearMap.mulLeft K (D.w 0)) :=
    Submodule.map_mono (le_mul_of_one_mem _ _ one)
  have bound := count_kernel (LinearMap.mulLeft K (D.w 0)) (M*B)
  rw [dim] at bound
  have eqP := four_numbers d1 d2 pair (rel.trans tripleDim) pr hidden_le dp
    (Submodule.finrank_mono sub) bound
  exact (Submodule.eq_of_le_of_finrank_le sub eqP).symm

theorem stable_four (hm : finrank K M = 4) (one : (1 : I → K) ∈ M) (live : ∀ i, active B i)
    (nz : ∀ x ∈ M, ∀ y ∈ B, x*y = 0 → x = 0 ∨ y = 0)
    (db : finrank K B = 12) (dim : finrank K (M*B) = 15)
    (low : finrank K (conductor B M) ≤ 4) : M * (M*B) ≤ M*B := by
  obtain ⟨D⟩ := labels hm one
  apply Submodule.mul_le.mpr
  intro x hx y hy
  have mem (j : Fin 4) : D.w j * y ∈ M*B := by
    let T := reorder D (Equiv.swap 0 j)
    have id : T.w 0 = D.w j := by simp [T,reorder]
    rw [← id]
    have h := (saturate_one T B one live nz db dim low).le
      (Submodule.mem_map_of_mem (f:=LinearMap.mulLeft K (T.w 0)) hy)
    obtain ⟨z,hz,eq⟩ := h
    change T.w 0 * z = T.w 0 * y at eq
    rw [← eq]
    exact Submodule.mul_mem_mul (T.mem _) hz
  obtain ⟨p,q,r,s,rfl⟩ := D.span x hx
  rw [add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (mem 0)) (Submodule.smul_mem _ _ (mem 1)))
    (Submodule.smul_mem _ _ (mem 2))) (Submodule.smul_mem _ _ (mem 3))

theorem if_four {a : Square K I} {η : V K} (prep : Prepared a η) (hr : Fintype.card I = 38)
    (low : finrank K (fullZ a η) ≤ 4) : 16 ≤ finrank K (allProducts a η) := by
  have bound := full_product_lower prep
  by_contra! small
  have hm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ prep.hη),Fintype.card_fin]
  have eq : finrank K (allProducts a η) = 15 := by omega
  exact not_stable prep hr (stable_four (B0 a η) hm prep.h1 (all_active prep) prep.hnz
    (b_dim _ _ prep.hη) eq low)

end
end High39.Growth
#print axioms High39.Growth.if_four
#print axioms High39.Growth.after_three
