module

public import ZeroDimension40

@[expose] public section

/-! A four-dimensional space of vector-valued symmetric forms with
pointwise collinear diagonals has a fixed image line. -/
namespace Length39.Small
open Matrix Module MMRank Projection44
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem second_order (a b c d e f g h k : K) (an : a ≠ 0)
    (eq : ∀ t : K, (a + t*b + t^2*c) * (t*d + t^2*e) =
      t^2*f * (g + t*h + t^2*k)) : d = 0 ∧ a*e = f*g := by
  have ad : 12 * (a*d) = 0 := by
    linear_combination 8 * eq 1 - 8 * eq (-1) - eq 2 + eq (-2)
  have dn : d = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp ad).resolve_left (by norm_num))).resolve_left an
  subst d
  refine ⟨rfl,?_⟩
  apply mul_left_cancel₀ (show (24:K) ≠ 0 by norm_num)
  linear_combination 16 * eq 1 + 16 * eq (-1) - eq 2 - eq (-2)

private theorem leading_pair (a b c d e f : K) (cn : c ≠ 0)
    (eq : ∀ t : K, (a + t*b + t^2*c) * (d + t*e + t^2*f) = 0) : d = 0 := by
  have cf : 24 * (c*f) = 0 := by
    linear_combination eq 2 + eq (-2) - 4 * eq 1 - 4 * eq (-1) + 6 * eq 0
  have fn : f = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp cf).resolve_left (by norm_num))).resolve_left cn
  subst f
  have ce : 12 * (c*e) = 0 := by
    linear_combination eq 2 - eq (-2) - 2 * eq 1 + 2 * eq (-1)
  have en : e = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp ce).resolve_left (by norm_num))).resolve_left cn
  subst e
  have cd : 2 * (c*d) = 0 := by
    linear_combination eq 1 + eq (-1) - 2 * eq 0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp cd).resolve_left (by norm_num))).resolve_left cn

variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable (B : D →ₗ[K] P3 K →ₗ[K] P3 K →ₗ[K] V K)
variable (symm : ∀ d u v, B d u v = B d v u)

omit [FiniteDimensional K D] [CharZero K] in
include symm in
theorem q_expansion (d : D) (u v : P3 K) (i : Fin 4) (t : K) :
    B d (u + t • v) (u + t • v) i =
      B d u u i + t * (2 * B d u v i) + t^2 * B d v v i := by
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,symm d v u,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (col : ∀ u d e i j, B d u u i * B e u u j = B e u u i * B d u u j)

set_option maxHeartbeats 800000 in
include symm col in
theorem fixed_diagonals (big : 4 ≤ finrank K D)
    (faithful : ∀ d, (∀ u v, B d u v = 0) → d = 0)
    (a : D) (u : P3 K) (i : Fin 4) (nz : B a u u i ≠ 0) :
    ∀ d v j, B a u u i * B d v v j = B d v v i * B a u u j := by
  let ev : D →ₗ[K] Dual K (P3 K) :=
    { toFun := fun d => (LinearMap.proj i).comp (B d u)
      map_add' := by intros; rw [map_add,LinearMap.add_apply,LinearMap.comp_add]
      map_smul' := by intros; rw [map_smul,LinearMap.smul_apply,LinearMap.comp_smul];rfl }
  have ker : ev.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_linearMap,finrank_self,mul_one,show finrank K (P3 K) = 3 by simp [P3]]
    omega)
  obtain ⟨w,hw,wn⟩ := ev.ker.ne_bot_iff.mp ker
  have kill (v : P3 K) : B w u v i = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hw) v
  have zero (j : Fin 4) : B w u u j = 0 := by
    have h := col u a w i j
    rw [kill,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left nz
  have fixed (v : P3 K) (j : Fin 4) : B a u u i * B w v v j = B w v v i * B a u u j := by
    refine (second_order _ (2 * B a u v i) (B a v v i) (2 * B w u v j) _ _
      _ (2 * B a u v j) (B a v v j) nz ?_).2
    intro t
    have h := col (u+t • v) a w i j
    simp only [q_expansion B symm,kill,zero,zero_add,mul_zero,add_zero] at h
    exact h
  have ex : ∃ v, B w v v i ≠ 0 := by
    by_contra! bad
    have van (v : P3 K) (j : Fin 4) : B w v v j = 0 := by
      have h := fixed v j
      rw [bad,zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left nz
    apply wn
    apply faithful
    intro v t
    funext j
    have h := q_expansion B symm w v t j 1
    rw [van,van v,van t] at h
    have e : 2 * B w v t j = 0 := by linear_combination -h
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  obtain ⟨x,hx⟩ := ex
  intro d v j
  have prod (y : P3 K) : B w y y i * (B a u u i * B d y y j - B d y y i * B a u u j) = 0 := by
    linear_combination B a u u i * col y w d i j + B d y y i * fixed y j
  apply sub_eq_zero.mp
  apply leading_pair (B w v v i) (2 * B w v x i) (B w x x i) _
    (B a u u i * (2 * B d v x j) - (2 * B d v x i) * B a u u j)
    (B a u u i * B d x x j - B d x x i * B a u u j) hx
  intro t
  have h := prod (v + t • x)
  simp only [q_expansion B symm] at h
  linear_combination h

end
end Length39.Small

#print axioms Length39.Small.fixed_diagonals
