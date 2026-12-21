module

public import SixRequired
public import Mathlib.RingTheory.Finiteness.Subalgebra

@[expose] public section

/-! If the columns active at every vector span a code A, any
pointwise quotient by the label forms acts on the d-th power of
A. The proof chooses a new independent label at each step. -/
namespace High39
open MMRank Module
noncomputable section
variable {K X I Z : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
variable (A : Submodule K (X → K)) (m : I → X → K) (q : I → Dual K Z) (z : X → Z)

structure Slots : Prop where
  mem : ∀ i, m i ∈ A
  fit : ∀ i, m i * (q i ∘ z) ∈ A
  span : ∀ w : Z, w ≠ 0 → A ≤ Submodule.span K (m '' {i | q i w ≠ 0})

def known (k : ℕ) (P : X → K) : Submodule K (Dual K Z) where
  carrier := {ℓ | P * (ℓ ∘ z) ∈ A^k}
  zero_mem' := by
    change P * (0 : X → K) ∈ A^k
    rw [mul_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    change P * ((x ∘ z)+(y ∘ z)) ∈ A^k
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro r x hx
    change P * (r • (x ∘ z)) ∈ A^k
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

namespace Slots
variable (D : Slots A m q z)
include D

omit [FiniteDimensional K Z] in
theorem extend (k : ℕ) (P : X → K) (hp : P ∈ A^k) (w : Z)
    (kill : ∀ ℓ ∈ known A z k P, ℓ w = 0) (i : I) (hi : q i w ≠ 0) :
    known A z k P < known A z (k+1) (P * m i) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro ℓ hℓ
    change P * m i * (ℓ ∘ z) ∈ A^(k+1)
    rw [pow_succ,mul_right_comm]
    exact Submodule.mul_mem_mul hℓ (D.mem i)
  intro le
  apply hi
  apply kill _ (le ?_)
  change P * m i * (q i ∘ z) ∈ A^(k+1)
  rw [pow_succ,mul_assoc]
  exact Submodule.mul_mem_mul hp (D.fit i)

theorem power (n k : ℕ) (P : X → K) (hp : P ∈ A^k)
    (low : finrank K Z ≤ finrank K (known A z k P) + n)
    (B : X → K) (hb : B ∈ A^n) (ℓ : Dual K Z) :
    P * B * (ℓ ∘ z) ∈ A^(k+n) := by
  induction n generalizing k P B with
  | zero =>
    have eq : known A z k P = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      simpa using low
    have h : P * (ℓ ∘ z) ∈ A^k := eq.ge (show ℓ ∈ (⊤ : Submodule K (Dual K Z)) from trivial)
    rw [mul_right_comm,pow_add]
    exact Submodule.mul_mem_mul h hb
  | succ n ih =>
    by_cases he : known A z k P = ⊤
    · have h : P * (ℓ ∘ z) ∈ A^k := he.ge (show ℓ ∈ (⊤ : Submodule K (Dual K Z)) from trivial)
      rw [mul_right_comm,pow_add]
      exact Submodule.mul_mem_mul h hb
    obtain ⟨φ,_,out⟩ := Set.not_subset.mp (show ¬ (⊤ : Submodule K (Dual K Z)) ≤ known A z k P from fun h => he (top_unique h))
    obtain ⟨ψ,nz,inc⟩ := Submodule.exists_le_ker_of_notMem out
    obtain ⟨w,rfl⟩ := (Module.evalEquiv K Z).surjective ψ
    have wn : w ≠ 0 := fun e => nz (by rw [e,map_zero];rfl)
    have kill (f : Dual K Z) (h : f ∈ known A z k P) : f w = 0 := inc h
    rw [pow_succ'] at hb
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro a ha b hbb
      have step (i : I) (hi : q i w ≠ 0) :
          P * (m i * b) * (ℓ ∘ z) ∈ A^(k+n.succ) := by
        have lt := Submodule.finrank_lt_finrank_of_lt (D.extend _ _ _ _ k P hp w kill i hi)
        have mem : P * m i ∈ A^(k+1) := by
          rw [pow_succ]
          exact Submodule.mul_mem_mul hp (D.mem i)
        rw [← mul_assoc P,show k+n.succ = k+1+n by omega]
        exact ih (k+1) _ mem (by omega) b hbb
      have inc : Submodule.span K (m '' {i | q i w ≠ 0}) ≤
          (A^(k+n.succ)).comap ((LinearMap.mulRight K (ℓ ∘ z)).comp
            ((LinearMap.mulLeft K P).comp (LinearMap.mulRight K b))) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,hi,rfl⟩
        exact step i hi
      exact inc (D.span w wn ha)
    intro a b ha hb'
    rw [mul_add,add_mul]
    exact Submodule.add_mem _ ha hb'

end Slots
end
end High39
