module

public import VanishFull40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

/-- Mixed contractions on fixed label sets are invariant under coefficient rescaling. -/
def marker (a : Square K I) (G : Set I) (m : Fin 4) : V K →ₗ[K] M4 K :=
  ∑ i : G, ((LinearMap.proj m).comp (a.W i * a.U i).mulVecLin).smulRight (a.V i)

def Generic (a : Square K I) (η : V K) : Prop :=
  ∀ G m, marker a G m η = 0 → ∀ θ, marker a G m θ = 0

theorem generic_open [Infinite K] (a : Square K I) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ η ∈ T, Generic a η := by
  let H := {q : Set I × Fin 4 // (marker a q.1 q.2).ker ≠ ⊤}
  let L (q : H) := (marker a q.val.1 q.val.2).ker
  let T := {x | ∀ q : H, x ∉ L q}
  have op : OpenLine K (Set.univ : Set (V K)) := by intro x hx y;simp
  obtain ⟨x,_,hx⟩ := op.avoid Set.univ_nonempty L (fun q => q.property)
  refine ⟨T,?_,⟨x,hx⟩,?_⟩
  · intro y hy z
    apply (Set.finite_iUnion (fun q : H => outside_open (L q) y (hy q) z)).subset
    intro c hc
    by_contra bad
    exact hc (fun q h => bad (Set.mem_iUnion.mpr ⟨q,show ¬ y+c • z ∉ L q from not_not.mpr h⟩))
  intro η h G m zero θ
  have top : (marker a G m).ker = ⊤ := by
    by_contra n
    exact h ⟨(G,m),n⟩ zero
  exact LinearMap.mem_ker.mp (top.ge trivial)

theorem scale (h : Generic a η) (c : I → Kˣ) : Generic (a.rescale c) η := by
  have eq (i : I) : (a.rescale c).W i * (a.rescale c).U i = a.W i * a.U i := by
    change (c i).val • a.W i * (((c i)⁻¹).val • a.U i) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,← mul_smul]
    simp
  intro G m
  have same : marker (a.rescale c) G m = marker a G m := by
    unfold marker
    apply Finset.sum_congr rfl
    intro i _
    rw [eq]
    rfl
  rw [same]
  exact h G m

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.generic_open
