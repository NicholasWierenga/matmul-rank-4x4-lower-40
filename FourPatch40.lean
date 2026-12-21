module

public import FourAttained40

@[expose] public section

/-! Persistence of the full column rank on a smaller open set of centers. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section Length39.Projected DefectRatio
variable {D : Submodule K (Maps K)}

theorem keep_rank (A : Data a η S 4) (hf : f ∈ S) (D : Submodule K (Maps K)) :
    ∃ T : Set (V K), OpenLine K T ∧ f ∈ T ∧ T ⊆ S ∧ ∃ v : V K,
      (∀ g ∈ T, g ⬝ᵥ v ≠ 0) ∧
      ∀ g ∈ T, finrank K (D.map (restrict f)) ≤ finrank K (D.map (restrict g)) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.win.center f hf).1
  let W := wedge (K:=K) (X:=D) (Y:=V K) D.subtype v
  let P := {g | finrank K (W g).ker ≤ finrank K (W f).ker}
  have op : OpenLine K P := kernel_open W _
  have eq (g : V K) (hg : g ∉ coordinateHyperplane v) :
      finrank K (D.map (restrict g)) + finrank K (W g).ker = finrank K D := by
    unfold W
    rw [wedge_ker (K:=K) (X:=D) (Y:=V K) D.subtype v g (fun h => hg ((dotProduct_comm _ _).trans h))]
    exact loss_eq D g
  have fn : f ∉ coordinateHyperplane v := fun h => zero_ne_one ((show v ⬝ᵥ f = 0 from h).symm.trans hv)
  refine ⟨(S ∩ P) ∩ {g | g ∉ coordinateHyperplane v},(A.win.line.inter op).inter (outside_open _),
    ⟨⟨hf,show finrank K (W f).ker ≤ _ from le_rfl⟩,fn⟩,fun _ h => h.1.1,v,fun _ h e => h.2 ((dotProduct_comm _ _).trans e),?_⟩
  rintro g ⟨⟨_,hp⟩,hg⟩
  exact (show ∀ a b c d e : ℕ, a+b=e → c+d=e → d≤b → a≤c by omega) _ _ _ _ _
    (eq _ fn) (eq _ hg) hp

theorem main_open [IsAlgClosed K] (A : Data a η S 4)
    (full : finrank K (fullZ a η) = 3) :
    ∃ T : Set (V K), Data a η T 4 ∧ T ⊆ S ∧
      ∀ f ∈ T, PairFree a η f ∧ RegularOutput a f ∧ finrank K (projectedMaps a η f) ≤ 4 := by
  obtain ⟨U,op,ne,out⟩ := output_open A.win.prep.hn
  obtain ⟨L,ol,nl,gen⟩ := pair_open A.win.prep
  have hit := meet_open S U A.win.line op A.win.live ne
  have live := meet_open _ _ (A.win.line.inter op) ol hit nl
  have sub : (S ∩ U) ∩ L ⊆ S := fun _ h => h.1.1
  refine ⟨_,⟨A.size,A.max,A.thin,A.triples,
    shrink A.win ((A.win.line.inter op).inter ol) live sub⟩,sub,?_⟩
  intro f h
  exact ⟨gen _ h.2,out _ h.1.2,Projected.jump_at_good A.win A.size (by omega)
    h.1.1 (out f h.1.2) (gen f h.2)⟩

end
end Length39.Four
