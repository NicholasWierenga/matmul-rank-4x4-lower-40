module

public import QuadraticLines40

@[expose] public section

/-! A nonzero quadratic minor stays nonzero for some nonzero
displacement along any line. -/
namespace Length39.Small
open Matrix Module MMRank Projection44
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable (B : D →ₗ[K] P3 K →ₗ[K] P3 K →ₗ[K] V K)

def qrow (u : P3 K) := (B.flip u).flip u

omit [FiniteDimensional K D] [CharZero K] in
theorem qrow_val (d : D) (u : P3 K) : qrow B u d = B d u u := rfl

private theorem quartic_const (a b c d e f g h i j k l : K)
    (eq : ∀ t : K, t ≠ 0 →
      (a+t*b+t^2*c)*(d+t*e+t^2*f) = (g+t*h+t^2*i)*(j+t*k+t^2*l)) :
    a*d = g*j := by
  linear_combination 5 * eq 1 (by norm_num) - 10 * eq 2 (by norm_num)
    + 10 * eq 3 (by norm_num) - 5 * eq 4 (by norm_num) + eq 5 (by norm_num)

omit [CharZero K] in
theorem small_cross (u : P3 K) (small : finrank K (qrow B u).range ≤ 1)
    (d e : D) (i j : Fin 4) :
    B d u u i * B e u u j = B e u u i * B d u u j := by
  by_cases z : B d u u = 0
  · simp [z]
  have sub : Submodule.span K {B d u u} ≤ (qrow B u).range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨d,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton z];exact small)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge
    (show B e u u ∈ (qrow B u).range from ⟨e,rfl⟩))
  rw [← hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

omit [CharZero K] [FiniteDimensional K D] in
theorem cross_small (u : P3 K)
    (cross : ∀ d e i j, B d u u i * B e u u j = B e u u i * B d u u j) :
    finrank K (qrow B u).range ≤ 1 := by
  by_cases z : (qrow B u).range = ⊥
  · rw [z,finrank_bot];omega
  obtain ⟨v,⟨d,rfl⟩,dn⟩ := (qrow B u).range.ne_bot_iff.mp z
  have sub : (qrow B u).range ≤ Submodule.span K {qrow B u d} := by
    rintro _ ⟨e,rfl⟩
    obtain ⟨t,ht⟩ := exists_smul_of_cross_products_zero (B d u u) (B e u u) dn
      (fun i j => by rw [sub_eq_zero,cross d e,mul_comm])
    exact Submodule.mem_span_singleton.mpr ⟨t,ht.symm⟩
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton dn)

theorem diagonal_move (symm : ∀ d u v, B d u v = B d v u)
    (u v : P3 K) (hi : 2 ≤ finrank K (qrow B u).range) :
    ∃ t : K, t ≠ 0 ∧ 2 ≤ finrank K (qrow B (u + t • v)).range := by
  by_contra! low
  have bad : finrank K (qrow B u).range ≤ 1 := by
    apply cross_small
    intro d e i j
    apply quartic_const _ (2 * B d u v i) (B d v v i) _ (2 * B e u v j) (B e v v j)
      _ (2 * B e u v i) (B e v v i) _ (2 * B d u v j) (B d v v j)
    intro t tn
    have h := small_cross B _ (Nat.le_of_lt_succ (low t tn)) d e i j
    simp only [q_expansion B symm] at h
    exact h
  omega

theorem diagonal_line (symm : ∀ d u v, B d u v = B d v u)
    (big : 4 ≤ finrank K D) (faithful : ∀ d, (∀ u v, B d u v = 0) → d = 0)
    (small : ∀ u, finrank K (qrow B u).range ≤ 1) :
    ∃ L : Submodule K (V K), finrank K L ≤ 1 ∧ ∀ d u v, B d u v ∈ L := by
  suffices ex : ∃ L : Submodule K (V K), finrank K L ≤ 1 ∧ ∀ d u, B d u u ∈ L by
    obtain ⟨L,dl,le⟩ := ex
    refine ⟨L,dl,?_⟩
    intro d u v
    apply (Submodule.smul_mem_iff _ (show (2:K) ≠ 0 by norm_num)).mp
    have eq : (2:K) • B d u v = B d (u+v) (u+v) - B d u u - B d v v := by
      simp only [map_add,LinearMap.add_apply,symm d v u,two_smul]
      abel
    rw [eq]
    exact L.sub_mem (L.sub_mem (le _ _) (le _ _)) (le _ _)
  by_cases h : ∃ d u i, B d u u i ≠ 0
  · obtain ⟨d,u,i,nz⟩ := h
    have non : B d u u ≠ 0 := fun e => nz (by rw [e];rfl)
    refine ⟨Submodule.span K {B d u u}, (finrank_span_singleton non).le,?_⟩
    intro e v
    apply (Submodule.smul_mem_iff _ nz).mp
    apply Submodule.mem_span_singleton.mpr
    refine ⟨B e v v i,?_⟩
    funext j
    exact (fixed_diagonals B symm (fun u => small_cross B u (small u)) big faithful d u i nz e v j).symm
  push Not at h
  exact ⟨⊥,by rw [finrank_bot];omega,fun d u => show B d u u = 0 from funext (h d u)⟩

end
end Length39.Small

#print axioms Length39.Small.diagonal_move
#print axioms Length39.Small.diagonal_line

