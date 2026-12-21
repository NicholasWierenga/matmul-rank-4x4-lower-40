module

public import Rank38
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section

/-! Elementary interpolation and reduction to coprime numerator
and denominator. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


omit [Fintype I] in
theorem red_pair (a b : K[X]) (hb : b ≠ 0) :
    ∃ p q r : K[X], IsCoprime p q ∧ q ≠ 0 ∧ r ≠ 0 ∧ a = r*p ∧ b = r*q := by
  classical
  let r := GCDMonoid.gcd a b
  have hr : r ≠ 0 := gcd_ne_zero_of_right hb
  exact ⟨a / r,b / r,r,isCoprime_div_gcd_div_gcd hb,right_div_gcd_ne_zero hb,hr,
    (EuclideanDomain.mul_div_cancel' hr (GCDMonoid.gcd_dvd_left a b)).symm,
    (EuclideanDomain.mul_div_cancel' hr (GCDMonoid.gcd_dvd_right a b)).symm⟩

omit [Fintype I] in
theorem pair_multiple {p q a b : K[X]} (hc : IsCoprime p q) (hq : q ≠ 0)
    (h : p * b = q * a) : ∃ c, a = p*c ∧ b = q*c := by
  have hd : q ∣ b := hc.symm.dvd_of_dvd_mul_left ⟨a,h⟩
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,?_,hc⟩
  apply mul_left_cancel₀ hq
  rw [← h,hc,mul_left_comm]

omit [Fintype I] in
theorem eval_pair_nonzero {p q : K[X]} (hc : IsCoprime p q) (x : K) :
    p.eval x ≠ 0 ∨ q.eval x ≠ 0 := by
  by_contra! h
  obtain ⟨a,b,e⟩ := hc
  have he := congrArg (eval x) e
  simp [h.1,h.2] at he

theorem roots_bound (s : I → K) (hs : Function.Injective s)
    (f : K[X]) (hf : f ≠ 0) (A : Set I) (h : ∀ i ∈ A, f.eval (s i) = 0) :
    A.ncard ≤ f.natDegree := by
  classical
  by_contra! hn
  rw [← Set.fintypeCard_eq_ncard] at hn
  exact hf (eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (hs.comp (Subtype.val_injective : Function.Injective (@Subtype.val I (· ∈ A)))) (fun i => h _ i.property) hn)

theorem interpolate (s : I → K) (hs : Function.Injective s)
    (f g : K[X]) (A : Set I) (hf : f.natDegree < A.ncard) (hg : g.natDegree < A.ncard)
    (h : ∀ i ∈ A, f.eval (s i) = g.eval (s i)) : f = g := by
  apply sub_eq_zero.mp
  by_contra hn
  have e := (roots_bound s hs _ hn A (by
    intro i hi
    rw [eval_sub,h i hi,sub_self])).trans (natDegree_sub_le f g)
  exact (not_lt_of_ge e) (max_lt hf hg)

end
end Rank39
