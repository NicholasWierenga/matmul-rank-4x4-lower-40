module

public import Scale334
public import Impossible334
public import Dense334

@[expose] public section

/-! A dense set of normalizations of a 26-product algorithm has
second conductor dimension at most three. -/
namespace Rank334
open MMRank Matrix Module Rank344 MvPolynomial
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def liftLinear (L : P K →ₗ[K] S K) (j : Fin 4) : MvPolynomial (Fin 3) K :=
  ∑ r, X r * C (L (Pi.single r 1) j)

theorem liftLinear_eval (L : P K →ₗ[K] S K) (j : Fin 4) (x : P K) :
    eval x (liftLinear L j) = L x j := by
  have eq : (∑ r, x r • (Pi.single r 1 : P K)) = x := by
    funext k
    simp [Pi.single_apply]
  conv_rhs => rw [← eq,map_sum]
  simp [liftLinear,Finset.sum_apply]

def topLift (L : P K →ₗ[K] S K) := liftLinear L 2 * (liftLinear L 0 - liftLinear L 1)
def botLift (L : P K →ₗ[K] S K) := liftLinear L 1 * (liftLinear L 0 - liftLinear L 2)

theorem ratio_extend {A : P K → Prop} (h : Dense A) (L R : P K →ₗ[K] S K)
    (he : ∀ x, A x → topRatio (L x) * botRatio (R x) = topRatio (R x) * botRatio (L x)) :
    ∀ x, topRatio (L x) * botRatio (R x) = topRatio (R x) * botRatio (L x) := by
  let p := topLift L * botLift R - topLift R * botLift L
  have evalp (x : P K) : eval x p = 0 ↔
      topRatio (L x) * botRatio (R x) = topRatio (R x) * botRatio (L x) := by
    simp only [p,topLift,botLift,topRatio,botRatio,map_sub,map_mul,liftLinear_eval,sub_eq_zero]
  exact fun x => (evalp x).mp (h.extend p (fun y hy => (evalp y).mpr (he y hy)) x)

variable [IsAlgClosed K] (a : Alg K I) (hr : Fintype.card I = 26)
include hr

theorem no_dense_four :
    ¬ Dense (fun η : P K => ∃ u : I → Kˣ, Window (a.rescale u) η ∧
      finrank K (Z (a.rescale u) η) = 4) := by
  intro h
  obtain ⟨t,ht,_⟩ := four_atoms a hr
  obtain ⟨η,u,w,hz⟩ := h.exists
  obtain ⟨F⟩ := last_frame (a.rescale u) (shift a t u) η w hz (shift_inj a t u ht)
  obtain ⟨E⟩ := first_frame (a.rescale u) (shift a t u) η w hz (shift_inj a t u ht)
  let f : LastFrame a t := ⟨F.y,F.biorthogonal,F.expansion⟩
  let e : FirstFrame a t := ⟨E.v,E.regular,E.pair,E.fourth⟩
  apply impossible a t f e hr η (ray_inj a t f e u η w hz ht)
  intro i j hi hj
  apply ratio_extend (h.and_open (good_open a t f))
  rintro x ⟨⟨s,wx,zx⟩,gx⟩
  exact ray_uniform a t f e s x wx zx ht gx i j hi hj

theorem dense_three :
    Dense (fun η : P K => ∃ u : I → Kˣ, Window (a.rescale u) η ∧
      finrank K (Z (a.rescale u) η) ≤ 3) := by
  let G (η : P K) := ∃ u : I → Kˣ, Window (a.rescale u) η ∧ finrank K (Z (a.rescale u) η) = 4
  let H (η : P K) := ∃ u : I → Kˣ, Window (a.rescale u) η ∧ finrank K (Z (a.rescale u) η) ≤ 3
  have h : Dense (fun η => G η ∨ H η) := by
    apply (dense_window a hr).of_imp
    rintro η ⟨u,w⟩
    have high := w.zhigh
    by_cases x : finrank K (Z (a.rescale u) η) = 4
    · exact Or.inl ⟨u,w,x⟩
    exact Or.inr ⟨u,w,by omega⟩
  exact h.cases.resolve_left (no_dense_four a hr)

end
end Rank334

#print axioms Rank334.no_dense_four
#print axioms Rank334.dense_three
