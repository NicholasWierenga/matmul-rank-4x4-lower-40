module

public import GrowthAt39

@[expose] public section

/-! Broad slices at length 39, including dimension nine. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

structure HighPair (n d : ℕ) : Prop where
  low : 6 ≤ n
  high : n ≤ 9
  pos : d < n
  two : n ≤ d + 2
  enough : 12 + 2*d ≤ 3*n + 2

theorem broad [Infinite K] (G : Window a η S n)
    (hr : Fintype.card I = 39) (cond : HighPair n (finrank K (fullZ a η)))
    (live : Live a η r) (rn : r ≠ 0)
    (hf : f ∈ S) (rf : r ⬝ᵥ f = 0)
    (v : V K) (vg : ∀ x ∈ S, x ⬝ᵥ v ≠ 0) :
    BroadSlice (localDefect a η r) v (S ∩ (coordinateHyperplane r : Set (V K))) n
      (finrank K (fullZ a η)) := by
  let P := coordinateHyperplane r
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim r rn)
  have line (x : V K) (hx : x ∈ S ∩ (P : Set (V K))) (g : V K) (hg : g ∈ P) :
      Set.Finite {t : K | x+t • g ∉ S ∩ (P : Set (V K))} :=
    (G.line x hx.1 g).subset (fun t ht h => ht ⟨h,P.add_mem hx.2 (P.smul_mem _ hg)⟩)
  refine ⟨fun x hx y hy => line x hx y hy.2,
    covers_slice S G.line P dp ⟨f,hf,rf⟩,fun x hx => vg x hx.1,?_,local_core G.prep.hη r,
    cond.enough,cond.pos,incoming_dim G.prep.hη live,?_⟩
  · intro x hx
    rw [← Submodule.finrank_map_subtype_eq (incoming a η r),
      local_fibre a η ((dotProduct_comm _ _).trans hx.2),G.dim x hx.1]
  intro W hW eq
  have cap := local_target G.prep live W hW
  have low := full_product_lower G.prep
  obtain ⟨_,_,_,_,_⟩ := cond
  by_cases few : finrank K (fullZ a η) ≤ 4
  · have := Length39.if_four G.prep hr few
    omega
  omega


end
end Length39
