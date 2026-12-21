module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! For a commutator of rank one, the vector in its range generates
a common invariant subspace inside the kernel of the commutator.
The trace argument works in every finite dimension. -/
namespace Rect33.Commuting
open Module
noncomputable section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {X Y : End K W} {b : W} {f : Dual K W}
variable (eq : X * Y - Y * X = f.smulRight b)

include eq

omit [FiniteDimensional K W] in
theorem pushX (v : W) (h : ∀ k : ℕ, f ((X ^ k) v) = 0) (k : ℕ) :
    Y ((X ^ k) v) = (X ^ k) (Y v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := DFunLike.congr_fun eq ((X ^ k) v)
    rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,LinearMap.smulRight_apply,
      h,zero_smul,sub_eq_zero,ih] at e
    rw [pow_succ',End.mul_apply,End.mul_apply,e]

omit [FiniteDimensional K W] in
theorem pushY (n : ℕ)
    (h : ∀ j : ℕ, j < n → ∀ k : ℕ, f ((X ^ k) ((Y ^ j) b)) = 0)
    (k i j : ℕ) (size : j + i = n) :
    (Y ^ i) ((X ^ k) ((Y ^ j) b)) = (X ^ k) ((Y ^ n) b) := by
  induction i generalizing j with
  | zero =>
    have e : j = n := by omega
    simp [e]
  | succ i ih =>
    rw [pow_succ,End.mul_apply,pushX eq _ (h j (by omega))]
    have step := ih (j+1) (by omega)
    rwa [pow_succ' Y j,End.mul_apply] at step

omit eq in
theorem cycle (T S : End K W) :
    LinearMap.trace K W (T*S) = LinearMap.trace K W (S*T) :=
  LinearMap.trace_comp_comm' S T

theorem weighted_trace (n : ℕ)
    (h : ∀ j : ℕ, j < n → ∀ k : ℕ, f ((X ^ k) ((Y ^ j) b)) = 0)
    (k q i : ℕ) (size : q + i = n + 1) :
    LinearMap.trace K W (Y ^ i * X ^ k * (X * Y ^ q - Y ^ q * X)) =
      (q : K) * f ((X ^ k) ((Y ^ n) b)) := by
  induction q generalizing i with
  | zero => simp
  | succ q ih =>
    have e : X * Y ^ (q+1) - Y ^ (q+1) * X =
        (X * Y ^ q - Y ^ q * X) * Y + Y ^ q * f.smulRight b := by
      rw [← eq,pow_succ]
      noncomm_ring
    have r : Y ^ i * X ^ k * (Y ^ q * f.smulRight b) =
        f.smulRight ((X ^ k) ((Y ^ n) b)) := by
      apply LinearMap.ext
      intro v
      simp only [End.mul_apply,LinearMap.smulRight_apply,map_smul,pushY eq n h k i q (by omega)]
    rw [e,mul_add,map_add,r,LinearMap.trace_smulRight,← mul_assoc,
      cycle _ Y,← mul_assoc,← mul_assoc,← pow_succ',
      ih (i+1) (by omega),Nat.cast_succ,add_mul,one_mul]

theorem vanishing [CharZero K] (n k : ℕ) : f ((X ^ k) ((Y ^ n) b)) = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have e := weighted_trace eq n ih k (n+1) 0 (by omega)
    rw [pow_zero,one_mul,mul_sub,map_sub,
      ← mul_assoc,← pow_succ, pow_succ' X,
      mul_assoc,cycle X,mul_assoc] at e
    rw [sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

end
end Rect33.Commuting
#print axioms Rect33.Commuting.vanishing
