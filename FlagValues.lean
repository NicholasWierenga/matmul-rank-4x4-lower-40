module

public import FlagProjective

@[expose] public section

/-! At most four values in total. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}

namespace Band
variable [Infinite K] (A : Band Q v S)
include A

variable (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (four : 4 ≤ finrank K (valueSpan Q v S))
include op ne cap four

theorem climb (n : ℕ) (hn : n+1 ≤ finrank K (valueSpan Q v S)) :
    ∃ P : Submodule K (V K), finrank K P = n+1 ∧ (S ∩ (P : Set (V K))).Nonempty ∧
      finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ n+1 := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := ne
    let P := Submodule.span K {f}
    have dp : finrank K P = 1 :=
      finrank_span_singleton (show f ≠ 0 from fun h => A.good f hf (by rw [h,zero_dotProduct]))
    refine ⟨P,dp,⟨f,hf,Submodule.subset_span (Set.mem_singleton _)⟩,?_⟩
    have sub : valueSpan Q v (S ∩ (P : Set (V K))) ≤ values Q v f := by
      apply values_le
      rintro g ⟨hg,gp⟩
      exact by_contra (fun h => outside h gp)
    exact (Submodule.finrank_mono sub).trans_eq (A.values_dim f hf)
  | succ n ih =>
    obtain ⟨P,dp,live,low⟩ := ih (by omega)
    obtain ⟨f,hf,out⟩ := strict_value (Q:=Q) (v:=v) (S:=S) (valueSpan Q v (S ∩ (P : Set (V K)))) (by omega)
    have fp : f ∉ P := fun e => out (in_values ⟨hf,e⟩)
    let R := P ⊔ Submodule.span K {f}
    have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
      (Submodule.subset_span (Set.mem_singleton f))
    have dr : finrank K R = n+1+1 := (Submodule.finrank_sup_span_singleton fp).trans
      (congrArg (· + 1) dp)
    refine ⟨R,dr,⟨f,hf,fr⟩,?_⟩
    apply (Submodule.finrank_mono (A.spread op ne cap four live hf out)).trans
    have hi := Submodule.finrank_sup_add_finrank_inf_eq
      (valueSpan Q v (S ∩ (P : Set (V K)))) (values Q v f)
    rw [A.values_dim f hf] at hi
    omega

omit four in
theorem four_values : finrank K (valueSpan Q v S) ≤ 4 := by
  by_contra! h
  obtain ⟨P,dp,_,_⟩ := A.climb op ne cap h.le 4 h
  have hi := P.finrank_le
  rw [show finrank K (V K) = 4 by simp [V],dp] at hi
  omega

end Band
end
end High39
