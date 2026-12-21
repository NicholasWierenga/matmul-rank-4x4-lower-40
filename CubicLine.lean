module

public import FullReduction

@[expose] public section

/-! Specialize a trilinear identity along an affine line without
dividing by small integers. -/
namespace Moving39
open Polynomial Module
noncomputable section
variable {K X Y Z W : Type*} [Field K] [Infinite K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]

theorem cubic_zero (a b c d : K) (S : Set K) (hs : S.Finite)
    (h : ∀ t ∉ S, a+t*b+t^2*c+t^3*d = 0) : d = 0 := by
  let p : K[X] := C a + C b * Polynomial.X^1 + C c * Polynomial.X^2 + C d * Polynomial.X^3
  have hp : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply hs.infinite_compl.mono
    intro t ht
    change p.eval t = 0
    rw [← h t ht]
    simp only [p,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    ring
  have e := congrArg (fun q : K[X] => q.coeff 3) hp
  simpa only [p,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero,
    show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,
    ite_false,ite_true,zero_add] using e

theorem trilinear_line (T : X →ₗ[K] Y →ₗ[K] Z →ₗ[K] W)
    (x x' : X) (y y' : Y) (z z' : Z) (S : Set K) (hs : S.Finite)
    (L : Submodule K W)
    (h : ∀ t ∉ S, T (x+t • x') (y+t • y') (z+t • z') ∈ L) : T x' y' z' ∈ L := by
  by_contra bad
  obtain ⟨φ,hn,le⟩ := Submodule.exists_le_ker_of_notMem bad
  apply hn
  apply cubic_zero (φ (T x y z)) (φ (T x' y z) + φ (T x y' z) + φ (T x y z'))
    (φ (T x' y' z) + φ (T x' y z') + φ (T x y' z')) _ S hs
  intro t ht
  have e : φ (T (x+t • x') (y+t • y') (z+t • z')) = 0 := le (h t ht)
  rw [← e]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end
end Moving39
