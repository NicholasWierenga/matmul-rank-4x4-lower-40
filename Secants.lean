module

public import CommonWeights

@[expose] public section

/-! Five unmatched labels would give too many roots of one
degree-eleven polynomial in the common subspace. -/
namespace Rank39
open Polynomial Module
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (t s : I → K) (w : I → K) (H : Submodule K K[X]) (p q : K[X])


theorem choose_zeros (hsub : H ≤ degreeLT K 12) (dim : 8 ≤ finrank K H) (G : Set I) (hg : G.ncard = 7) :
    ∃ f ∈ H, f ≠ 0 ∧ ∀ i ∈ G, f.eval (t i) = 0 := by
  classical
  let _ : FiniteDimensional K H := Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  let T := LinearMap.pi fun i : G => (sample (t i.val)).comp H.subtype
  have hn : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,hg]
    exact dim
  obtain ⟨f,hf,hn0⟩ := T.ker.ne_bot_iff.mp hn
  exact ⟨f.val,f.property,fun h => hn0 (Subtype.ext h),
    fun i hi => congrFun (LinearMap.mem_ker.mp hf) ⟨i,hi⟩⟩

variable (c : Common t s w H) (a : Change t s p q)
include c a

theorem nonconstant_fit (r : K) : p - C r*q ≠ 0 := by
  intro he
  have hc := Set.ncard_compl_add_ncard (bad t s p q)
  rw [Nat.card_eq_fintype_card,c.card] at hc
  have h := a.few
  have big : 1 < ((bad t s p q)ᶜ : Set I).ncard := by omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show ((bad t s p q)ᶜ : Set I).ncard ≠ 0 by omega)
  obtain ⟨j,hj,hn⟩ := Set.exists_ne_of_one_lt_ncard big i
  have same (k : I) (hk : k ∉ bad t s p q) : t k = r := by
    apply mul_right_cancel₀ (fit_denom t s p q a.cop k hk)
    rw [← fit_value t s p q k hk,sub_eq_zero.mp he,eval_mul,eval_C]
  exact hn (c.ht ((same j hj).trans (same i hi).symm))

theorem parameter_inj (i j : I) (hi : q.eval (s i) ≠ 0) (hj : q.eval (s j) ≠ 0)
    (he : p.eval (s i)/q.eval (s i) = p.eval (s j)/q.eval (s j)) : i = j := by
  by_contra hn
  let r := p.eval (s j)/q.eval (s j)
  have bound := roots_bound s c.hs _ (nonconstant_fit t s w H p q c a r) {i,j} (by
    intro k hk
    rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
    rcases Set.mem_insert_iff.mp hk with rfl|hh
    · exact (div_eq_iff hi).mp he
    · rw [Set.mem_singleton_iff.mp hh]
      exact (div_eq_iff hj).mp rfl)
  have low := bound.trans ((natDegree_sub_le _ _).trans (max_le a.dp
    (natDegree_mul_le_of_le (by simp : (C r).natDegree ≤ 0) a.dq)))
  simp [hn] at low

theorem unmatched (f : K[X]) (hf : f ∈ H) (fn : f ≠ 0)
    (G : Set I) (hg : G.ncard = 7) (hzero : ∀ i ∈ G, f.eval (t i) = 0)
    (A : Set I) (ha : A ⊆ bad t s p q) (has : A ⊆ G)
    (hn : ∀ i ∈ A, q.eval (s i) ≠ 0) :
    7 + A.ncard ≤ f.natDegree := by
  classical
  let x : (↥G ⊕ ↥A) → K :=
    Sum.elim (fun i => t i.val) (fun i => p.eval (s i.val)/q.eval (s i.val))
  have inj : Function.Injective x := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext (c.ht h))
    · exact (ratio_separation t s w H p q c a _ (ha j.property) (hn _ j.property) _ h.symm).elim
    · exact (ratio_separation t s w H p q c a _ (ha i.property) (hn _ i.property) _ h).elim
    · exact congrArg Sum.inr (Subtype.ext
        (parameter_inj t s w H p q c a _ _ (hn _ i.property) (hn _ j.property) h))
  have hz (i : ↥G ⊕ ↥A) : f.eval (x i) = 0 := by
    rcases i with i|i
    · exact hzero _ i.property
    have hv := transfer_root t s w H p q c a f hf i.val (hzero _ (has i.property))
    have hq := hn _ i.property
    have d := polynomial_lt (by decide) (c.bound hf)
    have e : p.eval (s i.val) = x (Sum.inr i) * q.eval (s i.val) := (div_eq_iff hq).mp rfl
    rw [ratio_eval _ _ _ (by omega) _ _ e] at hv
    exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hq)
  by_contra! ht
  exact fn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero f inj hz (by
    rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,hg]
    exact ht))

theorem four_bad : (bad t s p q).ncard ≤ 4 := by
  by_contra! he
  obtain ⟨A,hA,ha⟩ := Set.exists_subset_card_eq (show 5 ≤ (bad t s p q).ncard from he)
  obtain ⟨G,has,_,hg⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ A)
    (by omega : A.ncard ≤ 7) (by rw [Set.ncard_univ,Nat.card_eq_fintype_card,c.card]; decide)
  obtain ⟨f,hf,fn,hzero⟩ := choose_zeros t H c.bound c.dim G hg
  have hd := polynomial_lt (by decide) (c.bound hf)
  by_cases h : ∀ i ∈ A, q.eval (s i) ≠ 0
  · have low := unmatched t s w H p q c a f hf fn G hg hzero A hA has h
    omega
  push Not at h
  obtain ⟨i,hi,eq⟩ := h
  have hn : p.eval (s i) ≠ 0 := (eval_pair_nonzero a.cop _).resolve_right (not_not.mpr eq)
  have old := transfer_root t s w H p q c a f hf i (hzero _ (has hi))
  rw [ratio_infinity _ _ _ _ eq] at old
  have top := (mul_eq_zero.mp old).resolve_right (pow_ne_zero _ hn)
  have hi' : f.natDegree ≠ 11 := by
    intro e
    exact leadingCoeff_ne_zero.mpr fn ((coeff_natDegree (p := f)).symm.trans (e.symm ▸ top))
  let R := {j ∈ A | q.eval (s j) = 0}
  have small := (roots_bound s c.hs q a.qn R (fun _ hj => hj.2)).trans a.dq
  have cnt := Set.ncard_le_ncard (show A ⊆ (A \ R) ∪ R from fun j hj => by
    by_cases h : j ∈ R
    · exact Or.inr h
    · exact Or.inl ⟨hj,h⟩)
  have limit := cnt.trans (Set.ncard_union_le _ _)
  have high := unmatched t s w H p q c a f hf fn G hg hzero (A \ R)
    (fun _ h => hA h.1) (fun _ h => has h.1) (fun _ h he => h.2 ⟨h.1,he⟩)
  omega

end
end Rank39
