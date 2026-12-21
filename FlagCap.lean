module

public import FlagSteps

@[expose] public section

/-! A codimension bound forces two-dimensional sets of centers
to have at most two dimensions of values. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}

namespace Band
variable [Infinite K] {P : Submodule K (V K)}

theorem escape (op : OpenLine K S) (ne : S.Nonempty) (dp : finrank K P ≤ 3) :
    ∃ f ∈ S, f ∉ P := by
  have pn : P ≠ ⊤ := by
    intro h
    rw [h,finrank_top,show finrank K (V K) = 4 by simp [V]] at dp
    omega
  obtain ⟨f,hf,h⟩ := op.avoid ne (fun _ : Unit => P) (fun _ => pn)
  exact ⟨f,hf,h ()⟩

variable (A : Band Q v S)
include A

theorem step (op : OpenLine K S) (ne : S.Nonempty) (dp : finrank K P ≤ 3)
    (b : ℕ) (hb : b ≤ finrank K (valueSpan Q v S))
    (low : b ≤ finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) + 1) :
    ∃ R : Submodule K (V K), finrank K R = finrank K P + 1 ∧
      b ≤ finrank K (valueSpan Q v (S ∩ (R : Set (V K)))) ∧
      finrank K (generated Q (S ∩ (P : Set (V K)))) + b ≤
        finrank K (generated Q (S ∩ (R : Set (V K)))) := by
  let W := valueSpan Q v (S ∩ (P : Set (V K)))
  have pick : ∃ f ∈ S, f ∉ P ∧ (finrank K W < b → ¬values Q v f ≤ W) := by
    by_cases small : finrank K W < b
    · obtain ⟨f,hf,h⟩ := strict_value (Q:=Q) (v:=v) (S:=S) W (small.trans_le hb)
      exact ⟨f,hf,fun fp => h (in_values ⟨hf,fp⟩),fun _ => h⟩
    obtain ⟨f,hf,out⟩ := escape op ne dp
    exact ⟨f,hf,out,fun h => (small h).elim⟩
  obtain ⟨f,hf,out,bad⟩ := pick
  let R := P ⊔ Submodule.span K {f}
  let U := valueSpan Q v (S ∩ (R : Set (V K)))
  have sub : P ≤ R := le_sup_left
  have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
    (Submodule.subset_span (Set.mem_singleton f))
  have wu : W ≤ U := values_mono (fun _ h => ⟨h.1,sub h.2⟩)
  have big : b ≤ finrank K U := by
    by_contra! h
    have small := (Submodule.finrank_mono wu).trans_lt h
    have nw : ¬U ≤ W := fun e => bad small ((in_values
      (show f ∈ S ∩ (R : Set (V K)) from ⟨hf,fr⟩)).trans e)
    have hi := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge wu nw)
    change b ≤ finrank K W + 1 at low
    omega
  exact ⟨R,Submodule.finrank_sup_span_singleton out,big,
    (Nat.add_le_add_left big _).trans (A.grow_to sub f hf fr out)⟩

theorem flag_lower (op : OpenLine K S) (ne : S.Nonempty) (b : ℕ) (bb : 2 ≤ b) (bt : b ≤ 3)
    (hb : b ≤ finrank K (valueSpan Q v S)) :
    8 + b + finrank K (valueSpan Q v S) ≤ finrank K (generated Q S) := by
  obtain ⟨f,hf⟩ := ne
  have sn : S.Nonempty := ⟨f,hf⟩
  let P := Submodule.span K {f}
  have dp : finrank K P = 1 :=
    finrank_span_singleton (show f ≠ 0 from fun h => A.good f hf (by rw [h,zero_dotProduct]))
  have low := Submodule.finrank_mono (in_values (Q:=Q) (v:=v)
    (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.subset_span (Set.mem_singleton _)⟩))
  rw [A.values_dim f hf] at low
  obtain ⟨R,dr,vr,_⟩ := A.step op sn (show finrank K P ≤ 3 by omega) 2 (bb.trans hb) (by omega)
  have hr := A.start R vr
  obtain ⟨U,du,_,su⟩ := A.step op sn (show finrank K R ≤ 3 by omega) b hb (by omega)
  obtain ⟨g,hg,gu⟩ := escape op sn (show finrank K U ≤ 3 by omega)
  have := A.grow U g hg gu
  omega

theorem line_bound (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (four : 4 ≤ finrank K (valueSpan Q v S)) (dp : finrank K P ≤ 2) :
    finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ 2 := by
  by_contra! large
  have lo := A.start P large.le
  obtain ⟨U,du,_,su⟩ := A.step op ne (show finrank K P ≤ 3 by omega) 4 four (by omega)
  obtain ⟨g,hg,gu⟩ := escape op ne (show finrank K U ≤ 3 by omega)
  have := A.grow U g hg gu
  omega

end Band
end
end High39
