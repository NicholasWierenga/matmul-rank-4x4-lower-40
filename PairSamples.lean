module

public import PolynomialPairs
public import Interpolation39

@[expose] public section

/-! A common eight-space supplies pairs of degree at most eleven in
one parametrization with prescribed powers of the other as ratios. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


variable (t s : I → K)

structure SamplePair (j : ℕ) (a b : K[X]) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  da : a.natDegree ≤ 11
  db : b.natDegree ≤ 11
  rel : ∀ i, a.eval (s i) = t i ^ j * b.eval (s i)

structure Samples : Prop where
  ht : Function.Injective t
  hs : Function.Injective s
  card : Fintype.card I = 31
  pairs : ∀ j : ℕ, j ≤ 3 → ∀ A : Set I, A.ncard + j ≤ 3 →
    ∃ a b : K[X], SamplePair t s j a b ∧ ∀ i ∈ A, b.eval (s i) = 0

theorem make_samples (ht : Function.Injective t) (hs : Function.Injective s)
    (card : Fintype.card I = 31) (H : Submodule K K[X]) (sub : H ≤ degreeLT K 12)
    (hd : 8 ≤ finrank K H) (a : I → K) (ha : ∀ i, a i ≠ 0)
    (matchH : ∀ f ∈ H, ∃ g : K[X], g.natDegree ≤ 11 ∧ ∀ i, g.eval (s i) = a i * f.eval (t i)) :
    Samples t s := by
  classical
  refine ⟨ht,hs,card,?_⟩
  intro j hj A hA
  obtain ⟨f,hf,h0,hg,hv⟩ := pair_on H sub hd j hj (fun i : A => t i.val)
    (by rw [Set.fintypeCard_eq_ncard]; exact hA)
  obtain ⟨p,hp,ep⟩ := matchH _ hg
  obtain ⟨q,hq,eq⟩ := matchH _ hf
  have nz (f g : K[X]) (hf : f ∈ H) (h0 : f ≠ 0)
      (he : ∀ i, g.eval (s i) = a i * f.eval (t i)) : g ≠ 0 := by
    intro hz
    apply h0
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
    · intro i
      have h := he i
      rw [hz,eval_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (ha i)
    · rw [card]
      exact (polynomial_lt (by decide) (sub hf)).trans (by decide)
  refine ⟨p,q,⟨nz _ _ hg (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0) ep,nz _ _ hf h0 eq,hp,hq,?_⟩,?_⟩
  · intro i
    rw [ep,eq,eval_mul,eval_pow,eval_X,mul_left_comm]
  · intro i hi
    rw [eq,hv ⟨i,hi⟩,mul_zero]

def bad (p q : K[X]) : Set I := {i | p.eval (s i) ≠ t i * q.eval (s i)}

theorem samples_cross (h : Samples t s) {a b c d : K[X]} (x : SamplePair t s 1 a b)
    (y : SamplePair t s 1 c d) : a*d = b*c := by
  apply interpolate s h.hs _ _ Set.univ
  · rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.card]
    exact lt_of_le_of_lt natDegree_mul_le ((Nat.add_le_add x.da y.db).trans_lt (by decide))
  · rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.card]
    exact lt_of_le_of_lt natDegree_mul_le ((Nat.add_le_add x.db y.da).trans_lt (by decide))
  · intro i _
    rw [eval_mul,eval_mul,x.rel,y.rel]
    ring

end
end Rank39
