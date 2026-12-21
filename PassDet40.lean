module

public import Passing40

@[expose] public section

/-! Linear readouts and determinants commute with specialization. -/
namespace Length39.Charts
open Matrix Module
noncomputable section
variable {K X I : Type*} [Field K]
variable {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
variable {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

theorem Pass.scalar {f : X → K} {z : K} (h : Pass φ f z) : Spec φ f z := by
  intro ℓ
  have e (x : K) : ℓ x = x * ℓ 1 := by
    simpa using map_smul ℓ x (1:K)
  rw [show (fun x => ℓ (f x)) = (fun x => f x * ℓ 1) from funext (fun x => e _), e z]
  exact h.mul (Pass.const _ _)

namespace Spec

theorem coordinate [Fintype I] {u : X → I → A} {z : I → A}
    (h : ∀ i, Spec φ (fun x => u x i) (z i)) : Spec φ u z := by
  classical
  have expand (t : I → A) : (∑ i, LinearMap.single K (fun _ : I => A) i (t i)) = t := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have v := sum (u:=fun i x => LinearMap.single K (fun _ : I => A) i (u x i))
    (y:=fun i => LinearMap.single K (fun _ : I => A) i (z i))
    (fun i => (h i).map (LinearMap.single K (fun _ : I => A) i))
  simpa only [expand] using v

theorem determinant [FiniteDimensional K A] {p : X → Module.End K A} {q : Module.End K A}
    (hp : ∀ v : A, Spec φ (fun x => p x v) (q v)) :
    Pass φ (fun x => (p x).det) q.det := by
  let b := Module.finBasis K A
  simp only [← LinearMap.det_toMatrix b]
  apply Pass.det
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact hp (b j) (b.coord i)

end Spec
end
end Length39.Charts
