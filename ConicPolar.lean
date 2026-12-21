module

public import AmpleReady

@[expose] public section

/-! The factorized conic test controls all six quadratic readings. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38

omit [Fintype I] in
theorem polar_aux (x y a b q : P3 K)
    (all : ∀ p, (x ⬝ᵥ p)*(a ⬝ᵥ p) = (y ⬝ᵥ p)*(b ⬝ᵥ p))
    (xq : x ⬝ᵥ q = 0) (yq : y ⬝ᵥ q ≠ 0) (aq : a ⬝ᵥ q = 0) : b = 0 := by
  have bq : b ⬝ᵥ q = 0 := by
    have e := all q
    rw [xq,zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left yq
  funext i
  let v : P3 K := Pi.single i 1
  have h := all (q+v)
  rw [dotProduct_add,dotProduct_add,dotProduct_add,dotProduct_add,xq,aq,bq,zero_add,zero_add,
    zero_add,add_mul,all v] at h
  have z : (y ⬝ᵥ q)*(b ⬝ᵥ v) = 0 := add_right_cancel (h.symm.trans (zero_add _).symm)
  simpa [v] using (mul_eq_zero.mp z).resolve_left yq

omit [Fintype I] in
theorem polar_zero (x a : P3 K) (xn : x ≠ 0)
    (all : ∀ p, (x ⬝ᵥ p)*(a ⬝ᵥ p) = 0) : a = 0 := by
  obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ xn
  have nq : x ⬝ᵥ q ≠ 0 := by rw [dotProduct_comm,hq];exact one_ne_zero
  exact polar_aux 0 x 0 a q (by intro p;rw [zero_dotProduct,zero_mul,all]) (zero_dotProduct _)
    nq (zero_dotProduct _)

omit [Fintype I] in
theorem reads_independent (p : I → P3 K) (A : Set I) (detect : detects p A)
    (x y : P3 K) (ind : Independent x y) :
    ∃ q : P3 K, ∀ a b : P3 K, (∀ i ∈ A, (x ⬝ᵥ p i)*(a ⬝ᵥ p i) =
      (y ⬝ᵥ p i)*(b ⬝ᵥ p i)) → a ⬝ᵥ q = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨φ,nz,hs⟩ := Submodule.exists_le_ker_of_notMem ind.out
  let q := (dotProductEquiv K (Fin 3)).symm φ
  have read (t : P3 K) : t ⬝ᵥ q = φ t :=
    (dotProduct_comm t q).trans (DFunLike.congr_fun
      ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) t)
  refine ⟨q,?_⟩
  intro a b h ha
  have all := detect x y b a h
  have b0 := polar_aux x y a b q all
    (by rw [read];exact hs (Submodule.subset_span (Set.mem_singleton _)))
    (by rwa [read]) ha
  exact ⟨polar_zero x a ind.nx (by intro t;rw [all,b0,zero_dotProduct,mul_zero]),b0⟩

end
end Square39
