module

public import CountLabels344
public import LineSquare344
public import Ten344

@[expose] public section

/-! Contributions of the label directions at one drop are disjoint. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {I : Type*} [Fintype I] [IsAlgClosed K]
    {B : Response K Y} {u : Three K} {b : V K}
    {m : I → Form K} {W : I → Output K} (d : Labels B u b m W)

include d
omit [Fintype I] in
theorem line_drops (p : Dir m) :
    ∃ v : Fin (2 + bonus B p.val) → Three K,
      (∀ j, Drop B (v j)) ∧ (∀ j, p.val (v j) = 0) ∧
      (∀ j, v j ∉ Submodule.span K {u}) ∧
      ∀ j k, v j ∈ Submodule.span K {v k} → j = k := by
  obtain ⟨i,hi⟩ := p.property
  obtain ⟨w,hw,inj,out⟩ := full_at d i
  obtain ⟨X,H,eq,n,into⟩ := square_restriction d i
  obtain ⟨S,ds,good⟩ := pencil_drops u w d.un out B X H
    (into u (d.through i)) (into w hw) eq inj d.reg
  have num : S.card = 3 + bonus B p.val := ds.trans (by rw [n,hi];rfl)
  have enough : Fintype.card (Fin (2 + bonus B p.val)) ≤ Fintype.card ↥(S.erase 0) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    by_cases h : 0 ∈ S
    · have := Finset.card_erase_add_one h
      omega
    rw [Finset.erase_eq_of_notMem h]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  refine ⟨fun j => u - (e j).val • w,?_,?_,?_,?_⟩
  · exact fun j => good _ (Finset.mem_erase.mp (e j).property).2
  · intro j
    have p₀ : p.val u = 0 := by rw [← hi,d.through]
    have p₁ : p.val w = 0 := by rw [← hi,hw]
    rw [map_sub,map_smul,p₀,p₁,smul_zero,sub_zero]
  · intro j h
    apply (Finset.mem_erase.mp (e j).property).1
    exact pencil_distinct u w d.un out _ 0 (by rw [zero_smul,sub_zero];exact h)
  intro j k h
  exact e.injective (Subtype.ext (pencil_distinct u w d.un out _ _ h))

theorem through_all :
    (∑ p : Dir m, (2 + bonus B p.val)) + 1 ≤ 10 := by
  choose v good online apart unique using line_drops d
  let Idx := Σ p : Dir m, Fin (2 + bonus B p.val)
  let x : Option Idx → Three K
    | none => u
    | some ⟨p,j⟩ => v p j
  have drop : ∀ i, Drop B (x i)
    | none => ⟨d.un,b,d.bn,d.hit⟩
    | some ⟨p,j⟩ => good p j
  have sep : ∀ i j, i ≠ j → x i ∉ Submodule.span K {x j} := by
    rintro (_|⟨p,a⟩) (_|⟨q,c⟩) ne h
    · exact ne rfl
    · exact apart q c (parallel _ _ d.un h)
    · exact apart p a h
    by_cases e : p = q
    · subst q
      exact ne (by rw [unique p a c h])
    obtain ⟨i,ei⟩ := p.property
    obtain ⟨j,ej⟩ := q.property
    have diff : m j ≠ m i := fun z => e (Subtype.ext (ei.symm.trans (z.symm.trans ej)))
    have hn := different d j i diff (v p a) (by rw [ei];exact online p a) (apart p a)
    apply hn
    rw [ej]
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    change t • v q c = v p a at ht
    rw [← ht,map_smul,online,smul_zero]
  have bound := at_most_ten d.reg x drop sep
  simpa only [Fintype.card_option,Idx,Fintype.card_sigma,Fintype.card_fin] using bound

theorem impossible (low : 6 ≤ Fintype.card I) : False := by
  have x := through_all d
  have y := budget d
  omega

end
end Rect33.Five

#print axioms Rect33.Five.impossible

