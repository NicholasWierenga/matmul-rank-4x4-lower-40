module

public import SixRow39

@[expose] public section

/-! One high row in each chart suffices to bound the full
operator dimension by four. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


namespace Family
variable (A : Family a η S 6 v)
include A

theorem setting : High39.Last.Setting a η S v :=
  ⟨A.window,Nat.add_right_cancel A.core,A.good⟩

theorem full_six [Infinite K] : finrank K (fullMaps a η) ≤ 4 := by
  by_contra! bad
  let D := fullMaps a η
  have high (g : V K) (hg : g ∈ S) : finrank K (D.map (restrict g)) ≤ 4 :=
    (Submodule.finrank_mono (mapped_full _ _ _)).trans (A.upper g hg)
  have three (f : V K) (hf : f ∈ S) : finrank K (D.map (restrict f)) ≤ 3 := by
    by_contra! four
    have same : D.map (restrict f) = projectedMaps a η f :=
      Submodule.eq_of_le_of_finrank_le (mapped_full _ _ _) ((A.upper f hf).trans four)
    obtain ⟨w,wn,high_row⟩ := six_row A.window A.size hf
    let p := w.val
    have pn : p ≠ 0 := fun e => wn (Subtype.ext e)
    have fp : f ⬝ᵥ p = 0 := w.property
    let U := (LinearMap.applyₗ w : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] V K).domRestrict
      (projectedMaps a η f)
    have sub : U.range ≤ (evalAt D p).range := by
      rintro _ ⟨F,rfl⟩
      obtain ⟨G,hG,e⟩ := same.ge F.property
      exact ⟨⟨G,hG⟩,DFunLike.congr_fun e w⟩
    have lo := high_row.trans (Submodule.finrank_mono sub)
    have cap := loss_budget D A.window.line hf pn fp 4 high
    exact (show ∀ m k : ℕ, 4 < m → 3 ≤ k → 3*(m-4)+k ≤ m → False by omega) _ _ bad lo cap
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units A.window A.size hf
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have cap := loss_budget D A.window.line hf pn fp 3 three
  exact (show ∀ m k : ℕ, 4 < m → 3*(m-3)+k ≤ m → False by omega) _ _ bad cap

end Family

theorem start_six [IsAlgClosed K] (A : Data a η S 6) (five : finrank K (fullZ a η) = 5) :
    ∃ T v, Family a η T 6 v ∧ Nonempty (Common a η) := by
  obtain ⟨U,v,J⟩ := make_jump A.win (by rw [five])
  have one := J.constant_six A.size A.triples
  obtain ⟨T,op,ne,le,cap⟩ := Projected.jump_four J.window A.size (by rw [five];decide)
  exact ⟨T,v,⟨⟨shrink J.window op ne le,J.core,fun g hg => J.good _ (le hg)⟩,
    A.size,by decide,cap⟩,section_of_one J one⟩

end
end Length39.Section
#print axioms Length39.Section.Family.full_six
#print axioms Length39.Section.start_six
