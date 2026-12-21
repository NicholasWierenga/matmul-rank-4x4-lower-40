module

public import Conic

@[expose] public section

/-!
Six points with no common plane conic after a generic projection.
Take four basis points, and two further points x,y. The hypothesis
x₀y₀(x₁y₂−x₂y₁) ≠ 0 is enough. The proof works in characteristic two.
-/
namespace Projection44
open MMRank Module Matrix
noncomputable section

variable {K I : Type*} [Field K]

def crossA {R : Type*} [CommRing R] (f x : V R) : R :=
  (x 1 * f 3 - x 3 * f 1) * (x 0 * f 2 - x 2 * f 0)

def crossB {R : Type*} [CommRing R] (f x : V R) : R :=
  (x 2 * f 3 - x 3 * f 2) * (x 0 * f 1 - x 1 * f 0)

def crossDet {R : Type*} [CommRing R] (f x y : V R) : R :=
  crossA f x * crossB f y - crossB f x * crossA f y

def witness (x y : V K) : Prop :=
  x 0 ≠ 0 ∧ y 0 ≠ 0 ∧ x 1 * y 2 - x 2 * y 1 ≠ 0

theorem good_center [Infinite K] {A : Type*} [Fintype A]
    (L : A → Submodule K (V K)) (x y : V K) (h : witness x y) :
    ∃ f : V K, (∀ i, f i ≠ 0) ∧ crossDet f x y ≠ 0 ∧
      ∀ i, L i ≠ ⊤ → f ∉ L i := by
  classical
  let D : MvPolynomial (Fin 4) K := crossDet MvPolynomial.X
    (fun i => MvPolynomial.C (x i)) (fun i => MvPolynomial.C (y i))
  have ev (f : V K) : MvPolynomial.eval f D = crossDet f x y := by
    simp [D,crossDet,crossA,crossB]
  have nz : D ≠ 0 := by
    intro hz
    have van (t : K) : crossDet ![0,1,1,t] x y = 0 := by
      rw [← ev,hz,map_zero]
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
    have ht0 : t ≠ 0 := fun he => ht (by simp [he])
    have ht1 : t ≠ 1 := fun he => ht (by simp [he])
    have h1 := van 1
    have h2 := van t
    simp [crossDet,crossA,crossB] at h1 h2
    apply (mul_ne_zero (mul_ne_zero ht0 (sub_ne_zero.mpr ht1))
      (mul_ne_zero (mul_ne_zero h.1 h.2.1) h.2.2))
    linear_combination h2 - t*h1
  obtain ⟨g,hg,good⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => (1 : M4 K)) L
  let m : MvPolynomial (Fin 4) K := ∏ i : Fin 4, MvPolynomial.X i
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => MvPolynomial.X_ne_zero _)
  obtain ⟨f,hf⟩ := exists_eval_all_ne_zero (fun _ : Unit => D*g*m)
    (fun _ => mul_ne_zero (mul_ne_zero nz hg) hm)
  have he := hf ()
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff,ev] at he
  refine ⟨f,?_,he.1.1,?_⟩
  · simpa [m,map_prod,Finset.prod_ne_zero_iff] using he.2
  · intro i hi hf'
    apply hi
    apply top_unique
    intro z _
    simpa only [one_mulVec] using good f he.1.2 i () (by simpa only [one_mulVec] using hf') z

def qDiff (a b c d x : V K) : K := (a ⬝ᵥ x)*(d ⬝ᵥ x) - (b ⬝ᵥ x)*(c ⬝ᵥ x)
def mix (a b c d : V K) (i j : Fin 4) : K :=
  a i*d j + a j*d i - b i*c j - b j*c i

theorem expand_three (a b c d x : V K)
    (hd : ∀ i, a i*d i = b i*c i) (h3 : x 3 = 0) :
    qDiff a b c d x =
      mix a b c d 0 1 * x 0 * x 1 + mix a b c d 0 2 * x 0 * x 2 +
      mix a b c d 1 2 * x 1 * x 2 := by
  simp [qDiff,dotProduct,Fin.sum_univ_succ,h3,mix]
  linear_combination (x 0)^2*(hd 0) + (x 1)^2*(hd 1) + (x 2)^2*(hd 2)

theorem formula (a b c d f : V K)
    (hd : ∀ i, a i*d i = b i*c i)
    (ha : a ⬝ᵥ f = 0) (hb : b ⬝ᵥ f = 0) (hc : c ⬝ᵥ f = 0) (he : d ⬝ᵥ f = 0)
    (x : V K) :
    f 1 * f 2 * f 3 ^ 2 * qDiff a b c d x = f 3 *
      (mix a b c d 0 1 * f 1 * crossA f x + mix a b c d 0 2 * f 2 * crossB f x) := by
  let g := f - f 3 • (Pi.single 3 1 : V K)
  have hg : qDiff a b c d g = 0 := by
    simp only [g,qDiff,dotProduct_sub,dotProduct_smul,dotProduct_single,mul_one,
      ha,hb,hc,he,smul_eq_mul]
    linear_combination (f 3)^2 * (hd 3)
  rw [expand_three _ _ _ _ _ hd (by simp [g])] at hg
  simp [g] at hg
  let z := f 3 • x - x 3 • f
  have hz : qDiff a b c d z = f 3 ^ 2 * qDiff a b c d x := by
    simp only [z,qDiff,dotProduct_sub,dotProduct_smul,ha,hb,hc,he,smul_eq_mul]
    ring
  rw [expand_three _ _ _ _ _ hd (by simp [z,mul_comm])] at hz
  rw [mul_assoc (f 1*f 2),← hz]
  simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,crossA,crossB]
  linear_combination (f 3 * x 1 - x 3 * f 1) * (f 3 * x 2 - x 3 * f 2) * hg

theorem six_quadratic (a b c d f x y : V K)
    (hf : ∀ i, f i ≠ 0) (hw : crossDet f x y ≠ 0)
    (hd : ∀ i, a i*d i = b i*c i)
    (ha : a ⬝ᵥ f = 0) (hb : b ⬝ᵥ f = 0) (hc : c ⬝ᵥ f = 0) (he : d ⬝ᵥ f = 0)
    (hx : qDiff a b c d x = 0) (hy : qDiff a b c d y = 0) :
    ∀ v, qDiff a b c d v = 0 := by
  have h := formula a b c d f hd ha hb hc he
  have van (z : V K) (hz : qDiff a b c d z = 0) :
      mix a b c d 0 1 * f 1 * crossA f z + mix a b c d 0 2 * f 2 * crossB f z = 0 := by
    have ht := h z
    rw [hz,mul_zero] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left (hf 3)
  have h1 : mix a b c d 0 1 * f 1 = 0 := by
    apply mul_right_cancel₀ hw
    unfold crossDet
    linear_combination crossB f y * (van x hx) - crossB f x * (van y hy)
  have h2 : mix a b c d 0 2 * f 2 = 0 := by
    apply mul_right_cancel₀ hw
    unfold crossDet
    linear_combination crossA f x * (van y hy) - crossA f y * (van x hx)
  intro v
  have hv := h v
  rw [h1,h2,zero_mul,zero_mul,zero_add,mul_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (mul_ne_zero (hf 1) (hf 2))
    (pow_ne_zero _ (hf 3)))

end
end Projection44
