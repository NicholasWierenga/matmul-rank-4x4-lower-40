module

public import ShiftKernel

@[expose] public section

/-! Flag inequalities with an arbitrary one-dimensional jump
above the common kernel. -/
namespace Length39
open Module MMRank Projection44 Moving39 High39 Matrix
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) {S : Set (V K)} {f v : V K}

structure PencilLine (v : V K) (S : Set (V K)) : Prop where
  op : OpenLine K S
  ne : S.Nonempty
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0
  dim : ∀ f ∈ S, finrank K (fibre Q f) = finrank K Q.ker + 1

variable {Q}
namespace PencilLine
variable (A : PencilLine Q v S)
include A

omit [FiniteDimensional K Y] in
theorem specialize_many [Infinite K] (f : V K) (hf : f ∈ S) (g : V K) (_hg : g ∈ S)
    (bad : Set K) (fin : bad.Finite)
    (L : Submodule K X) (sub : ∀ t : K, t ∉ bad → f+t • g ∈ S → fibre Q (f+t • g) ≤ L) :
    fibre Q f ≤ L := by
  by_contra h
  have strict : fibre Q f ⊓ L < fibre Q f := lt_of_le_not_ge inf_le_left
    (fun e => h (e.trans inf_le_right))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  rw [A.dim f hf,← restricted_ker Q v L f (A.good f hf),Submodule.finrank_map_subtype_eq] at low
  let T := restrictedWedge Q v L
  let M := {x : V K | finrank K (T x).ker ≤ finrank K Q.ker}
  have op : OpenLine K M := kernel_open T (finrank K Q.ker)
  obtain ⟨c,hc⟩ := (fin.union ((A.op f hf g).union (op f (show finrank K (T f).ker ≤ finrank K Q.ker by unfold T;omega) g))).exists_notMem
  have cn : c ∉ bad := fun h => hc (Or.inl h)
  have good : f+c • g ∈ S := by_contra (fun h => hc (Or.inr (Or.inl h)))
  have inM : f+c • g ∈ M := by_contra (fun h => hc (Or.inr (Or.inr h)))
  have hi := restricted_ker Q v L _ (A.good _ good)
  rw [inf_eq_left.mpr (sub c cn good)] at hi
  have dim := A.dim _ good
  rw [← hi,Submodule.finrank_map_subtype_eq] at dim
  have z : finrank K Q.ker + 1 ≤ finrank K Q.ker := dim.ge.trans inM
  omega


omit [FiniteDimensional K Y] in
theorem values_dim (f : V K) (hf : f ∈ S) : finrank K (values Q v f) = 1 := by
  have h := fibre_size Q f v (A.good f hf)
  rw [A.dim _ hf] at h
  unfold values
  omega

theorem model : Band (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) v S := by
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] Y) _
  refine ⟨fun f hf g _ => A.op f hf g,A.good,?_,kernel_shift Q⟩
  intro f hf
  have h := fibre_size (K:=K) (X:=Model Q) (Y:=Y) (shifted Q) f v (A.good f hf)
  have vdim := A.values_dim f hf
  rw [← values_shift Q] at vdim
  rw [kernel_shift] at h
  unfold values at vdim
  exact h.symm.trans (by rw [vdim])

variable [Infinite K]

theorem lower (b : ℕ) (lb : 2 ≤ b) (ub : b ≤ 3)
    (big : b ≤ finrank K (valueSpan Q v S)) :
    finrank K Q.ker + 3 + b + finrank K (valueSpan Q v S) ≤ finrank K (generated Q S) := by
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] Y) _
  have high := A.model.flag_lower A.op A.ne b lb ub (by rw [span_shift];exact big)
  rw [span_shift] at high
  have d := size_shift Q S A.ne
  omega

theorem four (min : 5 ≤ finrank K Q.ker)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S)) :
    finrank K (valueSpan Q v S) ≤ 4 := by
  let _ : AddCommGroup Q.range := Submodule.addCommGroup (R:=K) (M:=V K →ₗ[K] Y) _
  rw [← span_shift]
  apply A.model.four_values A.op A.ne
  rw [span_shift]
  have d := size_shift Q S A.ne
  omega

end PencilLine
end
end Length39
