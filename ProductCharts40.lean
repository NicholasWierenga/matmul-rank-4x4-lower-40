module

public import FiniteCharts40
public import PassDet40

@[expose] public section

/-! A scalar function on a family of pairs of directions has
finite range if it is regular in normalized coordinates on every
affine patch. -/
namespace Length39.Charts
open Matrix Module
noncomputable section
variable {K X I : Type*} [Field K]
variable {R : Subalgebra K (X → K)} {φ : R →ₐ[K] K}
variable {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

variable {J : Type*} [Fintype I] [Fintype J]
variable (a : X → I → K) (b : X → J → K)

def products (p : I × J) : X → K := fun x => a x p.1 * b x p.2

abbrev PairPatch (p : I × J) := Patch (products a b p)

def left (p : I × J) (x : PairPatch a b p) := (a x.val p.1)⁻¹ • a x.val

def right (p : I × J) (x : PairPatch a b p) := (b x.val p.2)⁻¹ • b x.val

omit [Fintype I] [Fintype J] in
theorem live (p : I × J) (x : PairPatch a b p) :
    a x.val p.1 ≠ 0 ∧ b x.val p.2 ≠ 0 := mul_ne_zero_iff.mp x.property

theorem obtain_spec (φ : R →ₐ[K] K) (v : X → I → K)
    (mem : ∀ i, (fun x => v x i) ∈ R) (i : I) (one : ∀ x, v x i = 1) :
    ∃ u, u ≠ 0 ∧ Spec φ v u := by
  let u : I → K := fun j => φ ⟨_,mem j⟩
  have ok : Spec φ v u := Spec.coordinate (fun j =>
    Pass.scalar ⟨⟨_,mem j⟩,rfl,rfl⟩)
  have eq : u i = 1 := (ok (LinearMap.proj i)).eq_const one
  exact ⟨u,fun z => zero_ne_one ((congrFun z i).symm.trans eq),ok⟩

theorem finite_product [IsAlgClosed K] (an : ∀ x, a x ≠ 0) (bn : ∀ x, b x ≠ 0)
    (g : X → K)
    (cover : ∀ p : I × J, ∀ S : Subalgebra K (PairPatch a b p → K),
      ∀ ψ : S →ₐ[K] K, ∀ u, u ≠ 0 → Spec ψ (left a b p) u →
      ∀ v, v ≠ 0 → Spec ψ (right a b p) v →
      ∃ d : S, ψ d ≠ 0 ∧ d.val*(fun x => g x.val) ∈ S) :
    (Set.range g).Finite := by
  apply finite (products a b) g
  · intro x
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (an x)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (bn x)
    exact ⟨(i,j),mul_ne_zero hi hj⟩
  intro p
  let S := chart K (products a b) (products a b p)
  apply regular S _
  intro ψ
  have ml (i : I) : (fun x => left a b p x i) ∈ S := by
    have eq : (fun x => left a b p x i) =
        normalized (products a b p) (products a b (i,p.2)) := by
      funext x
      change (a x.val p.1)⁻¹ * a x.val i =
        (a x.val i * b x.val p.2) / (a x.val p.1 * b x.val p.2)
      rw [mul_div_mul_right _ _ (live a b p x).2,div_eq_mul_inv,mul_comm]
    rw [eq]
    exact normal_mem _ _ _
  have mr (j : J) : (fun x => right a b p x j) ∈ S := by
    have eq : (fun x => right a b p x j) =
        normalized (products a b p) (products a b (p.1,j)) := by
      funext x
      change (b x.val p.2)⁻¹ * b x.val j =
        (a x.val p.1 * b x.val j) / (a x.val p.1 * b x.val p.2)
      rw [mul_div_mul_left _ _ (live a b p x).1,div_eq_mul_inv,mul_comm]
    rw [eq]
    exact normal_mem _ _ _
  obtain ⟨u,un,hu⟩ := obtain_spec ψ _ ml p.1 (fun x => inv_mul_cancel₀ (live a b p x).1)
  obtain ⟨v,vn,hv⟩ := obtain_spec ψ _ mr p.2 (fun x => inv_mul_cancel₀ (live a b p x).2)
  exact cover p S ψ u un hu v vn hv

end
end Length39.Charts
#print axioms Length39.Charts.finite_product
