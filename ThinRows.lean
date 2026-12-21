module

public import SelectTriple
public import OpenRank

@[expose] public section

/-! A high-rank label excludes a common plane on the generic
hyperplane immediately. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


def Thin : Prop := ∀ H : Submodule K (V K), finrank K H = 2 →
  H ≤ coordinateHyperplane η → (∀ i, H ⊓ rowKernel a i ≠ ⊥) → False

theorem high_rows (i : I) (large : 3 ≤ rowRank a i) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧ ∀ y ∈ S, Thin a y := by
  by_cases h : rowKernel a i = ⊥
  · refine ⟨Set.univ,?_,Set.univ_nonempty,?_⟩
    · intro x hx z
      simp
    · intro y _ H _ _ all
      exact (all i) (by rw [h,inf_bot_eq])
  obtain ⟨x,hx,xn⟩ := (rowKernel a i).ne_bot_iff.mp h
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ xn
  have open' := outside_open (K:=K) (coordinateHyperplane x)
  refine ⟨_,open',⟨y,fun e => zero_ne_one ((show x ⬝ᵥ y = 0 from e).symm.trans
    ((dotProduct_comm x y).trans hy))⟩,?_⟩
  intro θ hθ H dh sub all
  have d := kernel_eq a i
  have low := Submodule.one_le_finrank_iff.mpr (all i)
  have cap : finrank K (rowKernel a i) ≤ 1 := by omega
  have eq := Submodule.eq_of_le_of_finrank_le (show H ⊓ rowKernel a i ≤ rowKernel a i from
    inf_le_right) (cap.trans low)
  have m : x ∈ H := (eq.ge hx).1
  exact hθ ((dotProduct_comm x θ).trans (sub m))

theorem meet_open [Infinite K] (S T : Set (V K)) (s : OpenLine K S) (t : OpenLine K T)
    (hs : S.Nonempty) (ht : T.Nonempty) : (S ∩ T).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have inj : Function.Injective (fun a : K => 1-a) := by intro a b e; change (1 : K)-a=1-b at e; exact sub_right_inj.mp e
  have exc := (s x hx (y-x)).union ((t y hy (x-y)).preimage inj.injOn)
  obtain ⟨c,hc⟩ := exc.exists_notMem
  refine ⟨x+c • (y-x),by_contra (fun h => hc (Or.inl h)),?_⟩
  have eq : x+c • (y-x) = y+(1-c) • (x-y) := by
    module
  rw [eq]
  exact by_contra (fun h => hc (Or.inr h))

end
end Moving39
