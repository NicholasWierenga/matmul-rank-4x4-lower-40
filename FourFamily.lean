module

public import ProjectedFour39

@[expose] public section

/-! A constant defect on an open family of centers, with the
projected rank-four bound. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


structure Family (a : Square K I) (η : V K) (S : Set (V K)) (n : ℕ) (v : V K) :
    Prop extends Jump a η S n v where
  size : Fintype.card I = 39
  lower : 5 ≤ n
  upper : ∀ f ∈ S, finrank K (projectedMaps a η f) ≤ 4

theorem shrink {T : Set (V K)} (G : Window a η S n) (op : OpenLine K T)
    (ne : T.Nonempty) (sub : T ⊆ S) : Window a η T n :=
  ⟨G.prep,op,ne,fun _ h => G.center _ (sub h),fun _ h => G.dim _ (sub h)⟩

namespace Family
variable (A : Family a η S n v)
include A

theorem narrow {T : Set (V K)} (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S) :
    Family a η T n v :=
  ⟨⟨shrink A.window op ne sub,A.core,fun _ h => A.good _ (sub h)⟩,
    A.size,A.lower,fun _ h => A.upper _ (sub h)⟩

theorem two (rn : r ≠ 0) : 2 ≤ finrank K (evalAt (fullMaps a η) r).range := by
  let L := coordinateOrthogonal (evalAt (fullMaps a η) r).range
  obtain ⟨p,hp⟩ := unit_row A.window.prep
  have live : Live a η p := fun i => by rw [hp];exact one_ne_zero
  have hi := occupied A.window.prep (fullZ a η) rn live
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ r))
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ p))
    L (fun z hz x hx => blocked_matrix (fun y => hx _ ⟨⟨_,full_in hz y⟩,rfl⟩))
  unfold L at hi
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  have high := A.lower
  have eq := A.core
  have low : 4 ≤ finrank K (fullZ a η) := by omega
  exact (show ∀ d m : ℕ, 4 ≤ d → d ≤ (4-(4-m))*3 → 2 ≤ m by omega) _ _ low hi

theorem projected_three [Infinite K] (seven : n = 7) (hf : f ∈ S)
    (u : coordinateHyperplane f) (un : u ≠ 0) :
    3 ≤ finrank K ((LinearMap.applyₗ u : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] V K).domRestrict
      (projectedMaps a η f)).range := by
  let T := (LinearMap.applyₗ u : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] V K).domRestrict
      (projectedMaps a η f)
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units A.window A.size hf
  have rn : u.val ≠ 0 := fun h => un (Subtype.ext h)
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have bound := occupied A.window.prep (atZ a η f) rn live
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ u.property)
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ fp)
    (coordinateOrthogonal T.range) (fun z hz x hx =>
      blocked_matrix (fun y => hx _ ⟨⟨_,projected_in hz y⟩,rfl⟩))
  rw [A.window.dim _ hf,seven,finrank_coordinateOrthogonal,Fintype.card_fin] at bound
  exact (show ∀ k : ℕ, 7 ≤ (4-(4-k))*3 → 3 ≤ k by omega) _ bound

end Family
end
end Length39.Section
