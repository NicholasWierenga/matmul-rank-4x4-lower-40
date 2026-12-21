module

public import CubicFit
public import CubicChange

@[expose] public section

/-! Two reciprocal cubic fits force a projective linear change
matching at least 23 of the 31 labels. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (t s : I → K) (p q u v : K[X])
variable (h : Samples t s) (g : Samples s t)
variable (f : ReducedFit t s p q) (r : ReducedFit s t u v)

abbrev matched := (bad t s p q ∪ bad s t u v)ᶜ

omit [Fintype I] in
theorem fit_value (i : I) (hi : i ∉ bad t s p q) :
    p.eval (s i) = t i * q.eval (s i) := not_not.mp hi

omit [Fintype I] in
theorem fit_denom (hc : IsCoprime p q) (i : I) (hi : i ∉ bad t s p q) :
    q.eval (s i) ≠ 0 := by
  intro he
  have zero := fit_value _ _ _ _ i hi
  rw [he,mul_zero] at zero
  exact (eval_pair_nonzero hc (s i)).elim (fun hn => hn zero) (fun hn => hn he)

include h g f r

theorem many_matched : 13 ≤ (matched t s p q u v).ncard := by
  have h1 := initial_count _ _ _ _ h f
  have h2 := initial_count _ _ _ _ g r
  have h3 := Set.ncard_union_le (bad t s p q) (bad s t u v)
  have h4 := Set.ncard_compl_add_ncard (bad t s p q ∪ bad s t u v)
  rw [Nat.card_eq_fintype_card,h.card] at h4
  unfold matched
  omega

theorem compose_cubic : cubic u p q = X * cubic v p q := by
  obtain ⟨hp,hq⟩ := max_le_iff.mp (degree_three _ _ _ _ h f)
  obtain ⟨hu,hv⟩ := max_le_iff.mp (degree_three _ _ _ _ g r)
  have n := many_matched t s p q u v h g f r
  apply interpolate s h.hs _ _ (matched t s p q u v)
  · exact (cubic_degree _ _ _ hp hq).trans_lt (by omega)
  · exact (natDegree_mul_le_of_le natDegree_X.le
      (cubic_degree _ _ _ hp hq)).trans_lt (by omega)
  · intro i hi
    have ht := fit_value t s p q i (fun e => hi (Or.inl e))
    have hs := fit_value s t u v i (fun e => hi (Or.inr e))
    rw [cubic_eval _ _ _ hu _ _ ht,eval_mul,eval_X,cubic_eval _ _ _ hv _ _ ht,hs,mul_assoc]

theorem mobius_degree : p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 := by
  obtain ⟨hu,hv⟩ := max_le_iff.mp (degree_three _ _ _ _ g r)
  have comp := compose_cubic t s p q u v h g f r
  have low (i : I) (hi : i ∈ matched t s p q u v) :
      (p - C (t i)*q).natDegree ≤ 1 :=
    linear_fiber u v p q hu hv f.cop comp (t i) (s i)
      (fit_value s t u v i (fun e => hi (Or.inr e)))
      (fit_denom s t u v r.cop i (fun e => hi (Or.inr e)))
  have n := many_matched t s p q u v h g f r
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (by omega : (matched t s p q u v).ncard ≠ 0)
  obtain ⟨j,hj,he⟩ := Set.exists_ne_of_one_lt_ncard
    (by omega : 1 < (matched t s p q u v).ncard) i
  exact two_linear_fibers p q _ _ (fun e => he (h.ht e)) (low j hj) (low i hi)

theorem mobius_count : (bad t s p q).ncard ≤ 8 := by
  have init := initial_count _ _ _ _ h f
  suffices 0 < rdeg p q by omega
  by_contra! hn
  have n := many_matched t s p q u v h g f r
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (by omega : (matched t s p q u v).ncard ≠ 0)
  obtain ⟨j,hj,he⟩ := Set.exists_ne_of_one_lt_ncard
    (by omega : 1 < (matched t s p q u v).ncard) i
  have hp := eq_C_of_natDegree_le_zero (max_le_iff.mp hn).1
  have hq := eq_C_of_natDegree_le_zero (max_le_iff.mp hn).2
  have lhs := fit_value t s p q j (fun e => hj (Or.inl e))
  have rhs := fit_value t s p q i (fun e => hi (Or.inl e))
  have nz := fit_denom t s p q f.cop i (fun e => hi (Or.inl e))
  apply he
  apply h.ht
  apply mul_right_cancel₀ nz
  rw [hp,hq,eval_C,eval_C] at lhs rhs
  rw [hq,eval_C,← lhs,← rhs]

end
end Rank39
