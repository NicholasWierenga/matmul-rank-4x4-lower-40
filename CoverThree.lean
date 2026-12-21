module

public import OpenRank

@[expose] public section

/-! An open set on a three-space supplies three independent
directions even after deleting one more hyperplane. -/
namespace Moving39
open MMRank Matrix Module Projection44
noncomputable section
variable {K : Type*} [Field K]

def coversThree (S : Set (V K)) : Prop :=
  ∀ L : Submodule K (V K), finrank K L ≤ 2 → ∃ f ∈ S, f ∉ L

theorem covers_slice [Infinite K] (S : Set (V K)) (line : OpenLine K S)
    (P : Submodule K (V K)) (dp : finrank K P = 3)
    (live : (S ∩ (P : Set (V K))).Nonempty) :
    coversThree (S ∩ (P : Set (V K))) := by
  intro L small
  obtain ⟨x,hx,hp⟩ := live
  by_cases hx0 : x ∈ L
  case neg => exact ⟨x,⟨hx,hp⟩,hx0⟩
  have bad : ¬P ≤ L := fun h => by have := Submodule.finrank_mono h;omega
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp bad
  obtain ⟨t,tn,good⟩ := line.line x hx y
  exact ⟨x+t • y,⟨good,P.add_mem hp (P.smul_mem _ hy)⟩,
    fun h => out ((Submodule.smul_mem_iff _ tn).mp ((L.add_mem_iff_right hx0).mp h))⟩

theorem slices_avoid [Infinite K] (S : Set (V K)) (line : OpenLine K S)
    (P : Submodule K (V K)) (dp : finrank K P = 3)
    (live : (S ∩ (P : Set (V K))).Nonempty) (L : Submodule K (V K))
    (out : ¬P ≤ L) :
    coversThree ((S ∩ (P : Set (V K))) ∩ {f | f ∉ L}) := by
  let T := S ∩ {f | f ∉ L}
  have op : OpenLine K T := line.inter (outside_open L)
  have ne : (T ∩ (P : Set (V K))).Nonempty := by
    obtain ⟨x,hx,hp⟩ := live
    by_cases xl : x ∈ L
    case neg => exact ⟨x,⟨hx,xl⟩,hp⟩
    obtain ⟨y,hy,yl⟩ := Set.not_subset.mp out
    obtain ⟨t,tn,good⟩ := line.line x hx y
    have h : x+t • y ∉ L := fun h => yl ((Submodule.smul_mem_iff _ tn).mp ((L.add_mem_iff_right xl).mp h))
    exact ⟨x+t • y,⟨good,h⟩,P.add_mem hp (P.smul_mem _ hy)⟩
  intro N low
  obtain ⟨f,⟨⟨a,b⟩,c⟩,n⟩ := covers_slice T op P dp ne N low
  exact ⟨f,⟨⟨a,c⟩,b⟩,n⟩

theorem triple (S : Set (V K)) (wide : coversThree S) :
    ∃ f ∈ S, ∃ g ∈ S, g ∉ Submodule.span K {f} ∧
      ∃ h ∈ S, h ∉ Submodule.span K {f,g} := by
  classical
  obtain ⟨f,hf,fn⟩ := wide ⊥ (by rw [finrank_bot];decide)
  obtain ⟨g,hg,gn⟩ := wide (Submodule.span K {f})
    (by rw [finrank_span_singleton (show f ≠ 0 from fn)];decide)
  have dim : finrank K (Submodule.span K {f,g}) ≤ 2 := by
    have hi := finrank_span_le_card (R:=K) ({f,g} : Set (V K))
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hi
    have e := hi.trans (Set.ncard_insert_le f {g})
    rw [Set.ncard_singleton] at e
    exact e
  exact ⟨f,hf,g,hg,gn,wide _ dim⟩

end
end Moving39
