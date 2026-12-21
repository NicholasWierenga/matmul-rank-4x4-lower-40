module

public import OpenProjection

@[expose] public section

/-! Choose an open set of centers with a fixed projected dimension.
All word spaces in the definition are unscaled. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

structure Window (S : Set (V K)) (n : ℕ) : Prop where
  prep : Prepared a η
  line : OpenLine K S
  live : S.Nonempty
  center : ∀ f ∈ S, Center a η f
  dim : ∀ f ∈ S, finrank K (atZ a η f) = n

theorem window_exists [Infinite K] (prep : Prepared a η)
    (av : ∀ G, η ∈ secondCols a G → secondCols a G = ⊤) :
    ∃ S n, Window a η S n := by
  classical
  obtain ⟨p,pn,centers⟩ := prepared_centers a η prep av
  let W := {f : V K | MvPolynomial.eval f p ≠ 0}
  obtain ⟨f,hf⟩ := exists_eval_all_ne_zero (fun _ : Unit => p) (fun _ => pn)
  have ex : ∃ n : ℕ, ∃ v ∈ W, finrank K (atZ a η v) = n := ⟨_,f,hf (),rfl⟩
  let n := Nat.find ex
  obtain ⟨y,hy,dy⟩ := Nat.find_spec ex
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ (centers y hy).1
  let T := {v : V K | r ⬝ᵥ v ≠ 0}
  let Q := {v : V K | finrank K (projectedTest a η r v).ker ≤ n}
  have rn : r ⬝ᵥ y ≠ 0 := by rw [hr];exact one_ne_zero
  have qo : OpenLine K Q := kernel_open _ _
  have to' : OpenLine K T := outside_open (coordinateHyperplane r)
  refine ⟨W ∩ T ∩ Q,n,prep,((polynomial_line p).inter to').inter qo,
    ⟨y,⟨hy,rn⟩,?_⟩,fun v hv => centers v hv.1.1,?_⟩
  · change finrank K (projectedTest a η r y).ker ≤ n
    rw [projected_ker _ _ _ _ rn]
    exact dy.le
  · intro v hv
    have hi := hv.2
    change finrank K (projectedTest a η r v).ker ≤ n at hi
    rw [projected_ker _ _ _ _ hv.1.2] at hi
    exact le_antisymm hi (Nat.find_min' ex ⟨v,hv.1.1,rfl⟩)

variable {a η} {S : Set (V K)} {n : ℕ}
namespace Window
variable (G : Window a η S n)
include G

theorem bounds [IsAlgClosed K] (hr : Fintype.card I = 38) : 4 ≤ n ∧ n ≤ 9 := by
  obtain ⟨f,hf⟩ := G.live
  rw [← G.dim f hf]
  exact projected_bounds _ _ _ hr (G.center f hf)

theorem narrow [IsAlgClosed K] (hr : Fintype.card I = 38) (hn : n = 4) (f : V K) (hf : f ∈ S) :
    ∃ c : I → Kˣ, ∃ J R, Ready (a.rescale c) η J R f ∧
      Narrow (a.rescale c) η J ∧ finrank K (Z3 (a.rescale c) η J) = 4 := by
  obtain ⟨fn,c,J,R,_,rd,safe⟩ := G.center f hf
  have hz := (projected_dimension _ _ _ _ _ _ rd fn).trans ((G.dim f hf).trans hn)
  exact ⟨c,J,R,rd,at_four _ _ _ _ _ rd hr safe hz,hz⟩

end Window
end
end Moving39
