module

public import SheetBase40

@[expose] public section

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable [CharZero K]
def constSet (a : Square K I) (η : V K) : Set K := entries a ∪ Set.range η ∪ entries a.rotate

omit [CharZero K] in
theorem const_finite (a : Square K I) (η : V K) : (constSet a η).Finite :=
  ((entries_finite a).union (Set.finite_range _)).union (entries_finite _)

abbrev Diff (K : Type*) [Field K] [CharZero K] := Derivation ℚ K K

variable {δ : Diff K}

theorem preserve (fixed : ∀ x ∈ constSet a η, δ x = 0) (still : δ ∘ f = 0)
    {X : M4 K} (h : X ∈ sheet a η f) : Three.tangent δ X ∈ sheet a η f := by
  have e : Three.Fixed a η δ :=
    ⟨fun x hx => fixed _ (Or.inl (Or.inl hx)), fun i => fixed _ (Or.inl (Or.inr ⟨i,rfl⟩))⟩
  have e' : Three.Fixed a.rotate η δ :=
    ⟨fun x hx => fixed _ (Or.inr hx), e.col⟩
  let M := dirs a η f
  let N := a.toCoefficients.gamma.range
  let D := conductor N M
  have dM (m : I → K) (hm : m ∈ M) : δ ∘ m ∈ M := by
    obtain ⟨x,hx,rfl⟩ := hm
    refine ⟨δ ∘ x,?_,(funext (e.words_diff x)).symm⟩
    change f ⬝ᵥ (δ ∘ x) = 0
    have eq (i) : δ (f i) = 0 := congrFun still i
    have k := congrArg δ (show f ⬝ᵥ x = 0 from hx)
    simpa [dotProduct,Derivation.leibniz,eq] using k
  have dN (m : I → K) (hm : m ∈ N) : δ ∘ m ∈ N := by
    obtain ⟨B,rfl⟩ := hm
    exact ⟨_,(funext (e'.beta_diff B)).symm⟩
  have rule (m d : I → K) : δ ∘ (m*d) = m*(δ ∘ d) + (δ ∘ m)*d := by
    funext i
    simp [Derivation.leibniz,mul_comm]
  have dD (d : I → K) (hd : d ∈ D) : δ ∘ d ∈ D := by
    apply mem_conductor.mpr
    intro m hm
    have t := dN _ (mem_conductor.mp hd m hm)
    rw [rule] at t
    exact (N.add_mem_iff_left (mem_conductor.mp hd _ (dM _ hm))).mp t
  have dP (t : I → K) (ht : t ∈ M*D) : δ ∘ t ∈ M*D := by
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro m hm d hd
      rw [rule]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul hm (dD _ hd))
        (Submodule.mul_mem_mul (dM _ hm) hd)
    intro x y hx hy
    rw [show δ ∘ (x+y) = δ ∘ x + δ ∘ y from funext fun i => map_add δ (x i) (y i)]
    exact Submodule.add_mem _ hx hy
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨s,rfl⟩ := mem_fibres.mp hB
  have eq (i) : δ (f i) = 0 := congrFun still i
  have add : Three.tangent δ (A + vecMulVec f s) = Three.tangent δ A + vecMulVec f (δ ∘ s) := by
    ext i j
    simp [Three.tangent,vecMulVec,Derivation.leibniz,eq]
  rw [add]
  apply Submodule.add_mem_sup
  · change a.toCoefficients.gamma (Three.tangent δ A) ∈ M * D
    have eq' : a.toCoefficients.gamma (Three.tangent δ A) = δ ∘ a.toCoefficients.gamma A :=
      (funext (e'.beta_diff A)).symm
    rw [eq']
    exact dP _ hA
  exact ⟨_,rfl⟩

end Glue
end
end Length39.Small

#print axioms Length39.Small.Glue.preserve

