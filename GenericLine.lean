module

public import ColumnMatch

@[expose] public section

/-! Choose a second point generically and retain infinitely many
points of the affine line in the same polynomial open set. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)


omit [Fintype I] in
theorem generic_avoid [Infinite K] {ι : Type*} [Fintype ι]
    (L : ι → Submodule K (V K)) (g : MvPolynomial (Fin 4) K) (hg : g ≠ 0) :
    ∃ y : V K, MvPolynomial.eval y g ≠ 0 ∧ ∀ i, y ∈ L i → L i = ⊤ := by
  classical
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) L
  obtain ⟨y,hy⟩ := exists_eval_all_ne_zero (fun _ : Unit => f*g) (fun _ => mul_ne_zero hf hg)
  have hn := hy ()
  rw [map_mul,mul_ne_zero_iff] at hn
  refine ⟨y,hn.2,?_⟩
  intro i hi
  apply top_unique
  intro x _
  have hall := good y hn.1 i () (by simpa only [one_mulVec] using hi) x
  simpa only [one_mulVec] using hall

omit [Fintype I] in
theorem on_line (g : MvPolynomial (Fin 4) K) :
    ∃ p : Polynomial K, ∀ t : K, p.eval t = MvPolynomial.eval (η+t • θ) g := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,by simp⟩
  | add x y hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨q,hq⟩ := hy
    exact ⟨p+q,fun t => by rw [Polynomial.eval_add,hp,hq,map_add]⟩
  | mul_X x i hx =>
    obtain ⟨p,hp⟩ := hx
    refine ⟨p * (Polynomial.C (η i) + Polynomial.X * Polynomial.C (θ i)),?_⟩
    intro t
    rw [Polynomial.eval_mul,hp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C,map_mul,MvPolynomial.eval_X]
    rfl

omit [Fintype I] in
theorem infinitely_good [Infinite K] (g : MvPolynomial (Fin 4) K)
    (h : MvPolynomial.eval η g ≠ 0) :
    Set.Infinite {t : K | MvPolynomial.eval (η+t • θ) g ≠ 0} := by
  obtain ⟨p,hp⟩ := on_line η θ g
  have hn : p ≠ 0 := by
    intro e
    have h0 := hp 0
    simp [e] at h0
    exact h h0.symm
  apply (Set.infinite_univ.sdiff (Polynomial.finite_setOfPred_isRoot hn)).mono
  intro t ht
  change MvPolynomial.eval (η+t • θ) g ≠ 0
  rw [← hp]
  exact ht.2

omit [Fintype I] in
theorem up_one (F : Submodule K (V K)) (x : V K) :
    finrank K ↥(F ⊔ Submodule.span K {x} : Submodule K (V K)) ≤ finrank K F + 1 := by
  by_cases h : x ∈ F
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
    omega
  exact (Submodule.finrank_sup_span_singleton h).le

end
end Rank39
