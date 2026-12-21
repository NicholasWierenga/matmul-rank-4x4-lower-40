module

public import RationalFit

@[expose] public section

/-! Repeating the comparison for squares and cubes improves the
degree bound and preserves the small exceptional set. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (t s : I → K) (p q : K[X]) (h : Samples t s) (f : ReducedFit t s p q)
include h f

theorem power_count (j : ℕ) (hj : j ≤ 3)
    (small : 11 + j * rdeg p q + (bad t s p q).ncard < 31) :
    j * rdeg p q + (3-j) ≤ 11 := by
  obtain ⟨A,_,ha⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set I))
    (show 3-j ≤ (Set.univ : Set I).ncard by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,h.card]; omega)
  obtain ⟨a,b,x,hz⟩ := h.pairs j hj A (by omega)
  let G := (bad t s p q)ᶜ
  have card : G.ncard + (bad t s p q).ncard = 31 := by
    unfold G
    rw [Set.ncard_compl_add_ncard,Nat.card_eq_fintype_card,h.card]
  have cross : p^j*b = q^j*a := by
    apply interpolate s h.hs _ _ G
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow]
      exact lt_of_le_of_lt (Nat.add_le_add
        (Nat.mul_le_mul_left j (le_max_left p.natDegree q.natDegree)) x.db)
        (by unfold rdeg at small; omega)
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_pow]
      exact lt_of_le_of_lt (Nat.add_le_add
        (Nat.mul_le_mul_left j (le_max_right p.natDegree q.natDegree)) x.da)
        (by unfold rdeg at small; omega)
    · intro i hi
      have he : p.eval (s i) = t i * q.eval (s i) := not_not.mp hi
      rw [eval_mul,eval_mul,eval_pow,eval_pow,he,mul_pow,x.rel]
      ring
  obtain ⟨c,cn,e,g,hd⟩ := factor_count t s p q x f.pn f.qn f.cop cross
  have le := roots_bound s h.hs _ cn A fun i hi => extra_zero _ _ _ _ x f.cop e g i (hz i hi)
  omega

theorem degree_three : rdeg p q ≤ 3 := by
  have init := initial_count t s p q h f
  have two := power_count t s p q h f 2 (by decide) (by omega)
  have three := power_count t s p q h f 3 (by decide) (by omega)
  omega

end
end Rank39
