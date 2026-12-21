module

public import Growth334

@[expose] public section

/-! A product of multiplier dimension two that grows cannot be
supported on only two projective multiplier directions. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem word_mem (u : P K) : word a η u ∈ M a η :=
  ⟨_,(hyperplaneInput η u).property,rfl⟩

theorem word_surj (n : Normal a η) (m : I → K) (hm : m ∈ M a η) :
    ∃ u, word a η u = m := by
  obtain ⟨A,hA,ha⟩ := hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η n.nonzero ⟨A,hA⟩
  exact ⟨u,(congrArg a.toCoefficients.alpha (congrArg Subtype.val hu)).trans ha⟩

theorem closure_fails (u : P K) (G : Set I) (g : Growing a η u G) :
    ¬∀ m ∈ M a η, ∀ n ∈ M a η, ∃ q ∈ M a η, ∀ i ∈ G, q i = m i * n i := by
  intro closed
  apply g.unstable
  obtain ⟨d,supp,img⟩ := g.image
  apply Submodule.mul_le.mpr
  intro m hm x hx
  rw [← img] at hx ⊢
  obtain ⟨n,hn,rfl⟩ := hx
  obtain ⟨q,hq,he⟩ := closed m hm n hn
  refine ⟨q,hq,?_⟩
  funext i
  change q i * d i = m i * (n i * d i)
  by_cases h : d i = 0
  · rw [h,mul_zero,mul_zero,mul_zero]
  rw [he i (by rw [supp]; exact h),mul_assoc]

theorem distinct_pair (w : Window a η) (u : P K) (G : Set I) (g : Growing a η u G) :
    ∃ i ∈ G, ∃ j ∈ G, ∃ v, word a η v i ≠ word a η v j := by
  have card := g.card
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.ncard ≠ 0)
  by_contra! h
  apply closure_fails a η u G g
  intro m hm n hn
  obtain ⟨v,rfl⟩ := word_surj a η w.toNormal m hm
  refine ⟨word a η v i • n,Submodule.smul_mem _ _ hn,?_⟩
  intro j hj
  change word a η v i * n j = word a η v j * n j
  rw [h i hi j hj v]

theorem distinct_three (w : Window a η) (u : P K) (G : Set I) (g : Growing a η u G) :
    ∃ i ∈ G, ∃ j ∈ G, ∃ k ∈ G,
      label a η i ≠ label a η j ∧ label a η i ≠ label a η k ∧ label a η j ≠ label a η k := by
  obtain ⟨i,hi,j,hj,t,d⟩ := distinct_pair a η w u G g
  have neq : label a η i ≠ label a η j := fun h => d (LinearMap.congr_fun h t)
  by_contra! h
  apply closure_fails a η u G g
  intro m hm n hn
  obtain ⟨v,rfl⟩ := word_surj a η w.toNormal m hm
  obtain ⟨x,rfl⟩ := word_surj a η w.toNormal n hn
  let a₁ := word a η v i * word a η x i
  let a₂ := word a η v j * word a η x j
  let c := (a₁-a₂) / (word a η t i - word a η t j)
  let b := a₁ - c * word a η t i
  have p : c * word a η t i + b = a₁ := by unfold b;ring
  have q : c * word a η t j + b = a₂ := by
    have e : c * (word a η t i - word a η t j) = a₁ - a₂ :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr d)
    unfold b
    rw [show c * word a η t j + (a₁ - c * word a η t i) =
        a₁ - c * (word a η t i - word a η t j) by ring,e,sub_sub_cancel]
  refine ⟨c • word a η t + b • (1 : I → K),
    Submodule.add_mem _ (Submodule.smul_mem _ _ (word_mem a η t))
      (Submodule.smul_mem _ _ w.one),?_⟩
  intro k hk
  change c * (label a η k t) + b * 1 = (label a η k v) * (label a η k x)
  rw [mul_one]
  by_cases e : label a η i = label a η k
  · rw [← e];exact p
  rw [← h i hi j hj k hk neq e]
  exact q

end
end Rank334

#print axioms Rank334.distinct_three
