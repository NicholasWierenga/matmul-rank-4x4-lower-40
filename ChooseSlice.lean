module

public import TensorLift
public import CleanCenter

@[expose] public section

/-! Fix a normalized row inside one good projection, then keep it
while varying the center in its orthogonal three-space. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


structure Incidence (S : Set (V K)) (F : Factor a η) where
  r : V K
  rn : r ≠ 0
  unit : ∀ i, words a η r i ≠ 0
  T : Set (V K)
  sub : T ⊆ S
  clean : T ⊆ Moving39.clean a η F.D
  live : T.Nonempty
  inP : T ⊆ coordinateHyperplane r
  line : ∀ f ∈ T, ∀ h ∈ coordinateHyperplane r, Set.Finite {t : K | f+t • h ∉ T}
  W : Submodule K (QuotB a η)
  dim : finrank K W = 3
  lift : V K →ₗ[K] W →ₗ[K] (I → K)
  recover : ∀ f ∈ coordinateHyperplane r, ∀ k : W, ∀ u : V K,
    (B0 a η).mkQ (words a η u * lift f k) = (f ⬝ᵥ u) • k.val

theorem incidence_slice [Infinite K] (S : Set (V K)) (op : OpenLine K S)
    (v : V K) (vgood : ∀ f ∈ S, f ⬝ᵥ v ≠ 0)
    (r : V K) (rn : r ≠ 0) (one : words a η r = 1)
    (f₀ : V K) (hf₀ : f₀ ∈ S) (rf : r ⬝ᵥ f₀ = 0)
    (hn : η ≠ 0) (fib : ∀ f ∈ S, finrank K (atZ a η f) = 4)
    (core : finrank K (fullZ a η) = 1) (J : Chart K)
    (lo : 29 ≤ finrank K (restricted a η J)) :
    SliceData (defect a η) v (S ∩ (coordinateHyperplane r : Set (V K))) := by
  let P := coordinateHyperplane r
  have dp : finrank K P = 3 := by
    have h : finrank K P + 1 = 4 := hyper_dim _ rn
    omega
  have line (f : V K) (hf : f ∈ S ∩ (P : Set (V K))) (g : V K) (hg : g ∈ P) :
      Set.Finite {t : K | f+t • g ∉ S ∩ (P : Set (V K))} :=
    (op f hf.1 g).subset (fun t ht h => ht ⟨h,P.add_mem hf.2 (P.smul_mem _ hg)⟩)
  refine ⟨fun f hf g hg => line f hf g hg.2,
    covers_slice S op P dp ⟨f₀,hf₀,rf⟩,fun f hf => vgood f hf.1,?_,?_,b_dim a η hn,?_⟩
  · intro f hf
    exact (fibre_dim a η r one f ((dotProduct_comm _ _).trans hf.2)).trans (fib f hf.1)
  · exact (core_dim a η hn r one).trans core
  · intro L le
    have cap := product_cap a η hn J L le
    have hi := chart_upper a η J hn
    omega

end
end Moving39
