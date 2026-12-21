module

public import FlagGrowth

@[expose] public section

/-! Adjoining a center to a flag. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}


omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem in_values {f : V K} (hf : f ∈ S) : values Q v f ≤ valueSpan Q v S :=
  Submodule.map_mono (fibre_in _ _ hf)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem values_le {W : Submodule K Y} (h : ∀ f ∈ S, values Q v f ≤ W) :
    valueSpan Q v S ≤ W := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le
  intro f
  exact Submodule.map_le_iff_le_comap.mp (h f.val f.property)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem values_mono (sub : T ⊆ S) : valueSpan Q v T ≤ valueSpan Q v S :=
  values_le (fun _ hf => in_values (sub hf))

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem choose_value {W : Submodule K Y} (bad : ¬ valueSpan Q v S ≤ W) :
    ∃ f ∈ S, ¬values Q v f ≤ W := by
  by_contra! h
  exact bad (values_le h)

namespace Band
variable (A : Band Q v S)
include A

omit A [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem outside {f g : V K}
    (ne : ¬values Q v g ≤ values Q v f) : g ∉ Submodule.span K {f} := by
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  apply ne
  apply Submodule.map_mono
  intro x hx u hu
  exact hx _ (by rw [smul_dotProduct,hu,smul_zero])

omit A [FiniteDimensional K X] in
theorem strict_value (W : Submodule K Y) (hw : finrank K W < finrank K (valueSpan Q v S)) :
    ∃ f ∈ S, ¬values Q v f ≤ W :=
  choose_value (fun h => hw.not_ge (Submodule.finrank_mono h))

variable [Infinite K]

theorem grow_to {P R : Submodule K (V K)} (sub : P ≤ R) (f : V K) (hf : f ∈ S)
    (fr : f ∈ R) (out : f ∉ P) :
    finrank K (generated Q (S ∩ (P : Set (V K)))) +
      finrank K (valueSpan Q v (S ∩ (R : Set (V K)))) ≤
      finrank K (generated Q (S ∩ (R : Set (V K)))) := by
  have h := (A.cut R).grow P f ⟨hf,fr⟩ out
  rwa [show S ∩ (R : Set (V K)) ∩ (P : Set (V K)) = S ∩ (P : Set (V K)) by
    ext g; exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,sub x.2⟩,x.2⟩⟩] at h

theorem start (P : Submodule K (V K)) (dp : 2 ≤ finrank K (valueSpan Q v (S ∩ (P : Set (V K))))) :
    6 + finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤
      finrank K (generated Q (S ∩ (P : Set (V K)))) := by
  let H := A.cut P
  obtain ⟨f,hf,_⟩ := strict_value (Q:=Q) (v:=v) (S:=S ∩ (P : Set (V K))) ⊥ (by rw [finrank_bot]; omega)
  obtain ⟨g,hg,ne⟩ := strict_value (Q:=Q) (v:=v) (S:=S ∩ (P : Set (V K))) (values Q v f) (by rw [A.values_dim f hf.1]; omega)
  have lo := H.grow (Submodule.span K {f}) g hg (outside ne)
  have sub := Submodule.finrank_mono (fibre_in Q f
    (show f ∈ S ∩ (P : Set (V K)) ∩ (Submodule.span K {f} : Set (V K)) from
      ⟨hf,Submodule.subset_span (Set.mem_singleton f)⟩))
  rw [A.dim f hf.1] at sub
  exact (Nat.add_le_add_right sub _).trans lo

end Band
end
end High39
