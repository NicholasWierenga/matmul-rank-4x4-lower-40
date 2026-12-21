module

public import TransposePencil

@[expose] public section

/-! Linear functionals on the moment curve are low-degree polynomials. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

open Polynomial

def moments (n : ℕ) (t : K) : Fin n → K := fun i => t^i.val
variable {n : ℕ}

theorem moments_poly (L : (Fin n → K) →ₗ[K] K) :
    ∃ f : K[X], f ∈ degreeLT K n ∧ (∀ t, f.eval t = L (moments n t)) ∧
      (f = 0 → L = 0) := by
  let a := (dotProductEquiv K (Fin n)).symm L
  let p := (degreeLTEquiv K n).symm a
  have read : degreeLTEquiv K n p = a := (degreeLTEquiv K n).apply_symm_apply a
  have eq (v : Fin n → K) : a ⬝ᵥ v = L v :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin n)).apply_symm_apply L) v
  refine ⟨p.val,p.property,?_,?_⟩
  · intro t
    rw [eval_eq_sum_degreeLTEquiv p.property t]
    change (∑ i, degreeLTEquiv K n p i * t^i.val) = _
    rw [read,← eq]
    rfl
  · intro h
    have hp : p = 0 := Subtype.ext h
    have ha : a = 0 := by rw [← read,hp,map_zero]
    apply LinearMap.ext
    intro v
    rw [← eq,ha,zero_dotProduct]
    rfl

theorem moments_span (S : Set K) (inf : S.Infinite)
    (L : (Fin n → K) →ₗ[K] K) (h : ∀ t ∈ S, L (moments n t) = 0) :
    L = 0 := by
  obtain ⟨p,_,eq,van⟩ := moments_poly L
  apply van
  apply p.eq_zero_of_infinite_isRoot
  exact inf.mono (fun t ht => (eq t).trans (h t ht))

theorem moments_good [Infinite K] (L : (Fin n → K) →ₗ[K] K) (hn : L ≠ 0) :
    {t : K | L (moments n t) ≠ 0}.Infinite := by
  obtain ⟨p,_,eq,van⟩ := moments_poly L
  have pn : p ≠ 0 := fun h => hn (van h)
  have roots : {t : K | p.IsRoot t}.Finite := finite_setOfPred_isRoot pn
  apply roots.infinite_compl.mono
  intro t ht h
  exact ht ((eq t).trans h)

theorem moments_truncate (S : Set K) (inf : S.Infinite)
    (L M : (Fin 6 → K) →ₗ[K] K)
    (h : ∀ t ∈ S, M (moments 6 t) = L (moments 6 t) * t^3) :
    ∃ a : P3 K, ∀ t : K, L (moments 6 t) = a ⬝ᵥ moments 3 t := by
  obtain ⟨p,_,pval,_⟩ := moments_poly L
  obtain ⟨q,dq,qval,_⟩ := moments_poly M
  have id : q = p*X^3 := by
    apply eq_of_infinite_eval_eq
    apply inf.mono
    intro t ht
    change eval t q = eval t (p*X^3)
    rw [qval,h t ht,eval_mul,pval,eval_pow,eval_X]
  have dp : p ∈ degreeLT K 3 := by
    by_cases pn : p = 0
    · rw [pn]; exact Submodule.zero_mem _
    rw [id,mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero pn (pow_ne_zero _ X_ne_zero)),
      natDegree_mul_X_pow 3 pn] at dq
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt pn]
    omega
  refine ⟨degreeLTEquiv K 3 ⟨p,dp⟩,?_⟩
  intro t
  rw [← pval,eval_eq_sum_degreeLTEquiv dp]
  rfl

end
end Square39
