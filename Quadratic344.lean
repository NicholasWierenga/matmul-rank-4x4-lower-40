module

public import HighBounds344

@[expose] public section

/-! Ten quadratic monomials in four variables suffice to count
a set separated by determinants of linear forms. -/
namespace Rect33
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

abbrev QuadPair := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

theorem quad_pairs : Fintype.card QuadPair = 10 := by decide

variable (x : I → V K)
def monomial (p : QuadPair) : I → K := fun i => x i p.val.1 * x i p.val.2
abbrev quadratics := Submodule.span K (Set.range (monomial x))

omit [Fintype I] in
theorem quadratic_size : finrank K (quadratics x) ≤ 10 := by
  have h := (Fintype.linearCombination K (monomial x)).finrank_range_le
  rw [Fintype.range_linearCombination,Module.finrank_fintype_fun_eq_card,quad_pairs] at h
  exact h

omit [Fintype I] in
theorem entry_product (i j : Fin 4) :
    (fun k => x k i * x k j) ∈ quadratics x := by
  apply Submodule.subset_span
  rcases le_total i j with h|h
  · exact ⟨⟨(i,j),h⟩,rfl⟩
  exact ⟨⟨(j,i),h⟩,funext fun k => mul_comm _ _⟩

omit [Fintype I] in
theorem quadratic_product (f g : V K →ₗ[K] K) :
    (fun k => f (x k) * g (x k)) ∈ quadratics x := by
  obtain ⟨p,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective f
  obtain ⟨q,rfl⟩ := (dotProductEquiv K (Fin 4)).surjective g
  have eq : (fun k => (p ⬝ᵥ x k) * (q ⬝ᵥ x k)) =
      ∑ i, ∑ j, (p j * q i) • (fun k => x k i * x k j) := by
    funext k
    simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (fun k => (p ⬝ᵥ x k) * (q ⬝ᵥ x k)) ∈ quadratics x
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (entry_product x i j)

theorem quadratic_count
    (detect : ∀ i, ∃ f g h k : V K →ₗ[K] K,
      f (x i) * g (x i) ≠ h (x i) * k (x i) ∧
      ∀ j, j ≠ i → f (x j) * g (x j) = h (x j) * k (x j)) :
    Fintype.card I ≤ 10 := by
  classical
  have single (i : I) : Pi.single i 1 ∈ quadratics x := by
    obtain ⟨f,g,h,k,ne,zero⟩ := detect i
    apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr ne)).mp
    have eq : (f (x i) * g (x i) - h (x i) * k (x i)) • Pi.single i 1 =
        (fun j => f (x j) * g (x j)) - (fun j => h (x j) * k (x j)) := by
      funext j
      by_cases hj : j = i
      · subst j;simp
      simp [hj,zero j hj]
    rw [eq]
    exact (quadratics x).sub_mem (quadratic_product x f g) (quadratic_product x h k)
  have full : quadratics x = ⊤ := by
    apply top_unique
    intro y _
    have eq : y = ∑ i, y i • Pi.single i 1 := by
      funext j
      simp [Pi.single_apply]
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single i)
  have h := quadratic_size x
  rwa [full,finrank_top,Module.finrank_fintype_fun_eq_card] at h

end
end Rect33

#print axioms Rect33.quadratic_count

