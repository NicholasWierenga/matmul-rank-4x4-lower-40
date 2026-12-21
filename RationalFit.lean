module

public import PairSamples

@[expose] public section

/-! A rational function of degree at most three fits all but at most
eight pairs of parameters. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (t s : I → K) (p q : K[X])

def rdeg : ℕ := max p.natDegree q.natDegree

structure ReducedFit : Prop where
  pn : p ≠ 0
  qn : q ≠ 0
  cop : IsCoprime p q
  cross : ∀ a b, SamplePair t s 1 a b → p*b = q*a

theorem start_fit (h : Samples t s) : ∃ p q, ReducedFit t s p q := by
  obtain ⟨a,b,w,_⟩ := h.pairs 1 (by decide) ∅ (by simp)
  obtain ⟨p,q,r,hc,hq,hr,hp,hb⟩ := red_pair a b w.bn
  have pn : p ≠ 0 := fun he => w.an (by rw [hp,he,mul_zero])
  refine ⟨p,q,pn,hq,hc,?_⟩
  intro c d x
  have eq := samples_cross t s h w x
  rw [hp,hb,mul_assoc,mul_assoc] at eq
  exact mul_left_cancel₀ hr eq

omit [Fintype I] in
theorem factor_count {j : ℕ} {a b : K[X]} (x : SamplePair t s j a b)
    (pn : p ≠ 0) (qn : q ≠ 0) (cop : IsCoprime p q)
    (h : p^j*b = q^j*a) :
    ∃ c : K[X], c ≠ 0 ∧ a = p^j*c ∧ b = q^j*c ∧
      j * rdeg p q + c.natDegree ≤ 11 := by
  obtain ⟨c,e,f⟩ := pair_multiple cop.pow (pow_ne_zero j qn) h
  have cn : c ≠ 0 := fun he => x.bn (by rw [f,he,mul_zero])
  refine ⟨c,cn,e,f,?_⟩
  have da := x.da
  have db := x.db
  rw [e,natDegree_mul (pow_ne_zero j pn) cn,natDegree_pow] at da
  rw [f,natDegree_mul (pow_ne_zero j qn) cn,natDegree_pow] at db
  unfold rdeg
  rcases le_total p.natDegree q.natDegree with le|le
  · rwa [max_eq_right le]
  · rwa [max_eq_left le]

omit [Fintype I] in
theorem bad_zero {a b c : K[X]} (x : SamplePair t s 1 a b)
    (e : a = p^1*c) (f : b = q^1*c) (i : I) (hi : i ∈ bad t s p q) :
    c.eval (s i) = 0 := by
  by_contra hn
  apply hi
  apply mul_right_cancel₀ hn
  have h := x.rel i
  rw [e,f,pow_one,pow_one,pow_one,eval_mul,eval_mul,← mul_assoc] at h
  exact h

omit [Fintype I] in
theorem extra_zero {j : ℕ} {a b c : K[X]} (x : SamplePair t s j a b)
    (cop : IsCoprime p q) (e : a = p^j*c) (f : b = q^j*c)
    (i : I) (hi : b.eval (s i) = 0) : c.eval (s i) = 0 := by
  have h := x.rel i
  rw [hi,mul_zero,e,eval_mul] at h
  rw [f,eval_mul] at hi
  rcases eval_pair_nonzero (show IsCoprime (p^j) (q^j) from cop.pow) (s i) with he|he
  · exact (mul_eq_zero.mp h).resolve_left he
  · exact (mul_eq_zero.mp hi).resolve_left he

theorem initial_count (h : Samples t s) (fit : ReducedFit t s p q) :
    (bad t s p q).ncard + rdeg p q ≤ 9 := by
  have crude : (bad t s p q).ncard ≤ 11 := by
    obtain ⟨a,b,x,_⟩ := h.pairs 1 (by decide) ∅ (by simp)
    obtain ⟨c,cn,e,f,hd⟩ := factor_count t s p q x fit.pn fit.qn fit.cop
      (by rw [pow_one,pow_one]; exact fit.cross _ _ x)
    exact (roots_bound s h.hs _ cn _ (bad_zero _ _ _ _ x e f)).trans (by omega)
  have big := Set.ncard_compl_add_ncard (bad t s p q)
  rw [Nat.card_eq_fintype_card,h.card] at big
  obtain ⟨A,ha,h2⟩ := Set.exists_subset_card_eq (show 2 ≤ ((bad t s p q)ᶜ : Set I).ncard by omega)
  obtain ⟨a,b,x,hz⟩ := h.pairs 1 (by decide) A (by omega)
  obtain ⟨c,cn,e,f,hd⟩ := factor_count t s p q x fit.pn fit.qn fit.cop
    (by rw [pow_one,pow_one]; exact fit.cross _ _ x)
  have le := roots_bound s h.hs _ cn (A ∪ bad t s p q) (by
    rintro i (hi|hi)
    · exact extra_zero _ _ _ _ x fit.cop e f i (hz i hi)
    · exact bad_zero _ _ _ _ x e f i hi)
  rw [Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ hi hj => ha hi hj))] at le
  omega

end
end Rank39
