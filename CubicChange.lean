module

public import Interpolation39

@[expose] public section

/-! A composition identity for cubic rational maps forces degree
one. We use divisibility to avoid arguments with derivatives. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


variable (p q u v : K[X])

def cubic : K[X] :=
  C (p.coeff 0)*v^3 + C (p.coeff 1)*u*v^2 + C (p.coeff 2)*u^2*v + C (p.coeff 3)*u^3

omit [Fintype I] in
theorem cubic_degree (hu : u.natDegree ≤ 3) (hv : v.natDegree ≤ 3) :
    (cubic p u v).natDegree ≤ 9 := by
  have cv (a : K) : (C a).natDegree ≤ 0 := by simp
  have vs : (v^2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have us : (u^2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have vc : (v^3).natDegree ≤ 9 := by rw [natDegree_pow]; omega
  have uc : (u^3).natDegree ≤ 9 := by rw [natDegree_pow]; omega
  unfold cubic
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le_of_le (cv _) uc))
  refine (natDegree_add_le _ _).trans
    (max_le ?_ (natDegree_mul_le_of_le (natDegree_mul_le_of_le (cv _) us) hv))
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le_of_le (cv _) vc) (natDegree_mul_le_of_le (natDegree_mul_le_of_le (cv _) hu) vs))

omit [Fintype I] in
theorem cubic_eval (hp : p.natDegree ≤ 3) (x t : K) (h : u.eval x = t * v.eval x) :
    (cubic p u v).eval x = p.eval t * (v.eval x)^3 := by
  rw [eval_eq_sum_range' (n := 4) (show p.natDegree < 4 by omega) t]
  simp [cubic,Finset.sum_range_succ,h]
  ring

omit [Fintype I] in
theorem cubic_dvd (hp : p.natDegree ≤ 3) (t : K) :
    u-C t*v ∣ cubic p u v - C (p.eval t)*v^3 := by
  refine ⟨C (p.coeff 1)*v^2 +
    C (p.coeff 2)*v*(u+C t*v) + C (p.coeff 3)*(u^2+u*(C t*v)+(C t*v)^2),?_⟩
  rw [eval_eq_sum_range' (n := 4) (show p.natDegree < 4 by omega) t]
  simp [cubic,Finset.sum_range_succ]
  ring

omit [Fintype I] in
theorem linear_fiber (hp : p.natDegree ≤ 3) (hq : q.natDegree ≤ 3)
    (hc : IsCoprime u v) (comp : cubic p u v = X * cubic q u v)
    (t x : K) (hr : p.eval t = x * q.eval t) (hn : q.eval t ≠ 0) :
    (u-C t*v).natDegree ≤ 1 := by
  have hd : u-C t*v ∣ v^3 * (C (q.eval t)*(X-C x)) := by
    have he : v^3 * (C (q.eval t)*(X-C x)) =
        (cubic p u v - C (p.eval t)*v^3) - X*(cubic q u v - C (q.eval t)*v^3) := by
      rw [comp,hr,map_mul]
      ring
    rw [he]
    exact dvd_sub (cubic_dvd _ _ _ hp t) (dvd_mul_of_dvd_right (cubic_dvd _ _ _ hq t) _)
  have cop : IsCoprime (u - C t*v) v := by
    obtain ⟨a,b,h⟩ := hc
    exact ⟨a,b + a*C t,by linear_combination h⟩
  have hdiv := cop.pow_right.dvd_of_dvd_mul_left hd
  have un := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)
  have le := natDegree_le_of_dvd hdiv (mul_ne_zero un.ne_zero (X_sub_C_ne_zero x))
  rwa [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hn),natDegree_X_sub_C] at le

omit [Fintype I] in
theorem two_linear_fibers (x y : K) (h : x ≠ y) (hx : (u-C x*v).natDegree ≤ 1)
    (hy : (u-C y*v).natDegree ≤ 1) : u.natDegree ≤ 1 ∧ v.natDegree ≤ 1 := by
  have hv : v.natDegree ≤ 1 := by
    have he : C (x-y) * v = (u-C y*v) - (u-C x*v) := by rw [map_sub]; ring
    rw [← natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)),he]
    exact (natDegree_sub_le _ _).trans (max_le hy hx)
  have hcv := natDegree_mul_le_of_le (by simp : (C x).natDegree ≤ 0) hv
  have hu := (natDegree_add_le (u-C x*v) (C x*v)).trans (max_le hx hcv)
  rw [sub_add_cancel] at hu
  exact ⟨hu,hv⟩

end
end Rank39
