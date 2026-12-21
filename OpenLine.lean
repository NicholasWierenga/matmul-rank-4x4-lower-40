module

public import PencilRestriction

@[expose] public section

/-! Only finiteness of exceptional points along affine lines is
needed to choose the auxiliary projections. -/
namespace Moving39
open Module Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def OpenLine (K : Type*) [Field K] {X : Type*} [AddCommGroup X] [Module K X]
    (S : Set X) : Prop := ∀ x ∈ S, ∀ y : X, Set.Finite {t : K | x + t • y ∉ S}

theorem OpenLine.inter {S T : Set X} (s : OpenLine K S) (t : OpenLine K T) :
    OpenLine K (S ∩ T) := by
  intro x hx y
  apply ((s x hx.1 y).union (t x hx.2 y)).subset
  intro c hc
  by_cases e : x+c • y ∈ S
  · exact Or.inr (fun h => hc ⟨e,h⟩)
  · exact Or.inl e

theorem OpenLine.preimage {T : Set Y} (t : OpenLine K T) (f : X →ₗ[K] Y) :
    OpenLine K (f ⁻¹' T) := by
  intro x hx y
  have h := t _ hx (f y)
  exact h.subset (by intro c hc; change f (x+c • y) ∉ T at hc; rwa [map_add,map_smul] at hc)

theorem OpenLine.avoid [Infinite K] {ι : Type*} [Finite ι] {S : Set X} (s : OpenLine K S)
    (ne : S.Nonempty) (L : ι → Submodule K X) (proper : ∀ i, L i ≠ ⊤) :
    ∃ x ∈ S, ∀ i, x ∉ L i := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L proper
  have single (i : ι) : {t : K | x+t • y ∈ L i}.Finite := by
    apply Set.Subsingleton.finite
    intro t ht u hu
    by_contra h
    have m : (t-u) • y ∈ L i := by
      rw [sub_smul,show t • y - u • y = (x+t • y) - (x+u • y) by abel]
      exact (L i).sub_mem ht hu
    exact hy i ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr h)).mp m)
  obtain ⟨c,hc⟩ := ((s x hx y).union (Set.finite_iUnion single)).exists_notMem
  exact ⟨x+c • y,by_contra (fun h => hc (Or.inl h)),
    fun i hi => hc (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩))⟩

theorem OpenLine.line [Infinite K] {S : Set X} (s : OpenLine K S) (x : X) (hx : x ∈ S)
    (y : X) : ∃ t : K, t ≠ 0 ∧ x+t • y ∈ S := by
  obtain ⟨c,hc⟩ := ((s x hx y).insert 0).exists_notMem
  exact ⟨c,fun h => hc (Or.inl h),by_contra (fun h => hc (Or.inr h))⟩

open Polynomial
theorem polynomial_line (p : MvPolynomial (Fin 4) K) :
    OpenLine K {f : V K | MvPolynomial.eval f p ≠ 0} := by
  intro x hx y
  let a : Fin 4 → K[X] := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)
  let q := MvPolynomial.eval₂Hom Polynomial.C a p
  have id (t : K) : Polynomial.eval t q = MvPolynomial.eval (x+t • y) p := by
    unfold q
    clear hx q
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add f g h k => rw [map_add,eval_add,h,k,map_add]
    | mul_X f i h =>
      rw [map_mul,eval_mul,h,map_mul]
      simp [a]
      exact Or.inl (mul_comm _ _)
  have qn : q ≠ 0 := fun h => hx (by simpa [h] using (id 0).symm)
  have finite : {t : K | q.IsRoot t}.Finite := finite_setOfPred_isRoot qn
  apply finite.subset
  intro t ht
  exact (id t).trans (not_not.mp ht)

end
end Moving39
