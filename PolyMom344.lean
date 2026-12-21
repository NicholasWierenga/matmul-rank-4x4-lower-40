module

public import Grid344

@[expose] public section

/-! Every word in a six-term progression is a polynomial of degree
at most five at each moment position. A quadratic comparison therefore
needs only eleven distinct positions. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial
variable {X : Code K I} {r : Sequence K I} {p q : Reader K I}

def different (X : Code K I) (p q : Reader K I) :=
  ∃ x ∈ X, p x = 0 ∧ q x ≠ 0

omit [Fintype I] in
theorem polynomial_view (span : Spans X r) (x : I → K) (hx : x ∈ X) :
    ∃ f : Polynomial K, f.natDegree ≤ 5 ∧
      ∀ (p : Reader K I) (t : K), Moments r p t → p x = p (r 0) * f.eval t := by
  rw [← span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    refine ⟨Polynomial.X ^ j,by rw [natDegree_X_pow];exact Nat.le_of_lt_succ hj,?_⟩
    intro p t ht
    rw [eval_pow,eval_X]
    exact ht.2 j hj
  | zero =>
    exact ⟨0,by simp,fun p t _ => by simp⟩
  | add x y _ _ ih ik =>
    obtain ⟨f,df,hf⟩ := ih
    obtain ⟨g,dg,hg⟩ := ik
    refine ⟨f+g,(natDegree_add_le _ _).trans (max_le df dg),?_⟩
    intro p t ht
    rw [map_add,eval_add,hf p t ht,hg p t ht,mul_add]
  | smul c x _ ih =>
    obtain ⟨f,df,hf⟩ := ih
    refine ⟨C c * f,natDegree_mul_le.trans (by simp [df]),?_⟩
    intro p t ht
    rw [map_smul,smul_eq_mul,eval_mul,eval_C,hf p t ht,mul_left_comm]

omit [Fintype I] in
theorem moment_separate (span : Spans X r) {t u : K}
    (a : Moments r p t) (b : Moments r q u) (dif : different X p q) : t ≠ u := by
  intro e
  subst u
  obtain ⟨x,hx,zero,nz⟩ := dif
  obtain ⟨f,_,hf⟩ := polynomial_view span x hx
  rw [hf p t a] at zero
  exact nz ((hf q t b).trans (mul_eq_zero_of_right _ ((mul_eq_zero.mp zero).resolve_left a.1)))

def agrees (p : Reader K I) (x y v w : I → K) := p x * p y = p v * p w

omit [Fintype I] in
theorem extend_minor {J : Type*} [Fintype J] (card : 11 ≤ Fintype.card J)
    (span : Spans X r) (P : J → Reader K I)
    (pos : ∀ i, ∃ t, Moments r (P i) t)
    (dif : ∀ i j, i ≠ j → different X (P i) (P j))
    {x y v w : I → K} (hx : x ∈ X) (hy : y ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (ok : ∀ i, agrees (P i) x y v w) {t : K} (m : Moments r p t) :
    agrees p x y v w := by
  choose u hu using pos
  have inj : Function.Injective u := by
    intro i j e
    by_contra ne
    exact moment_separate span (hu i) (hu j) (dif i j ne) e
  obtain ⟨f,df,hf⟩ := polynomial_view span x hx
  obtain ⟨g,dg,hg⟩ := polynomial_view span y hy
  obtain ⟨a,da,ha⟩ := polynomial_view span v hv
  obtain ⟨b,db,hb⟩ := polynomial_view span w hw
  let F := f*g - a*b
  have represents (q : Reader K I) (s : K) (h : Moments r q s) :
      (q (r 0))^2 * F.eval s = q x * q y - q v * q w := by
    rw [hf q s h,hg q s h,ha q s h,hb q s h]
    simp only [F,eval_sub,eval_mul]
    ring
  have roots (i : J) : F.eval (u i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 (hu i).1)
    rw [represents _ _ (hu i)]
    exact sub_eq_zero.mpr (ok i)
  have small : F.natDegree ≤ 10 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add df dg))
      (natDegree_mul_le.trans (Nat.add_le_add da db))
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F inj roots
    (Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ small) card))
  apply sub_eq_zero.mp
  rw [← represents p t m,zero,eval_zero,mul_zero]

end
end Rect33.Two

#print axioms Rect33.Two.extend_minor

