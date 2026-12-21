module

public import PencilCases334

@[expose] public section

/-! At z = 3, each member of the fixed pencil supplies a row
annihilating the normalizing column. At every label we obtain a
proportionality of ordinary linear forms. -/
namespace Rank334
open MMRank Matrix Module Rank344 MvPolynomial
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def pol3 (f : P K →ₗ[K] K) : MvPolynomial (Fin 3) K :=
  ∑ j, X j * C (f (Pi.single j 1))

theorem pol3_eval (f : P K →ₗ[K] K) (x : P K) : eval x (pol3 f) = f x := by
  have eq : (∑ j, x j • (Pi.single j 1 : P K)) = x := by
    funext k
    simp [Pi.single_apply]
  conv_rhs => rw [← eq,map_sum]
  simp [pol3]

theorem dense_quad {A : P K → Prop} (h : Dense A) (R T : Module.End K (P K))
    (z : ∀ y, A y → R y ⬝ᵥ T y = 0) : ∀ x, R x ⬝ᵥ T x = 0 := by
  let p := ∑ j, pol3 ((LinearMap.proj j).comp R) * pol3 ((LinearMap.proj j).comp T)
  have ep (x : P K) : eval x p = R x ⬝ᵥ T x := by simp [p,pol3_eval,dotProduct]
  intro x
  rw [← ep]
  exact h.extend p (fun y hy => (ep y).trans (z y hy)) x

def rowMap (A : Col K) (V : Matrix (Fin 3) (Fin 4) K) : Module.End K (P K) :=
  V.mulVecLin.comp A

variable (a : Alg K I) (L : PencilSpace K) [IsAlgClosed K]

theorem pure_at (D : Col K) (hd : D ∈ L.space) (η : P K) (c : Chosen a L 3 η) :
    ∃ g : P K, g ≠ 0 ∧ g ⬝ᵥ η = 0 ∧ ∀ i, ∃ k : K, ∀ x : P K,
      g ⬝ᵥ rowMap D (a.V i) x = k * (x ⬝ᵥ (a.U i *ᵥ η)) := by
  obtain ⟨s,w,z,eq⟩ := c
  obtain ⟨g,gn,ge,r,hr⟩ := pure _ _ w z D (eq.ge hd)
  refine ⟨g,gn,ge,?_⟩
  intro i
  refine ⟨scale s i * r.val i,?_⟩
  intro x
  have h := congrFun (second_beta (a.rescale s) η r x) i
  rw [hr] at h
  change trace (a.V i * vecMulVec (D x) g) =
    trace ((scale s i • a.U i) * vecMulVec η x) * r.val i at h
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,Matrix.smul_mul,trace_smul,
    mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ x,smul_eq_mul] at h
  exact h.trans (by ring)

theorem forced_skew (h : Dense (Chosen a L 3)) (D : Col K) (hd : D ∈ L.space) (i : I)
    (sur : Function.Surjective (rowMap D (a.V i))) :
    ∀ x : P K, x ⬝ᵥ (a.U i *ᵥ rowMap D (a.V i) x) = 0 := by
  let M := rowMap D (a.V i)
  let E := LinearEquiv.ofBijective M ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩
  suffices hh : ∀ y : P K, E.symm y ⬝ᵥ (a.U i *ᵥ y) = 0 by
    intro x
    have h' := hh (E x)
    rw [LinearEquiv.symm_apply_apply] at h'
    exact h'
  apply dense_quad h E.symm.toLinearMap (a.U i).mulVecLin
  intro y hy
  obtain ⟨g,gn,ge,all⟩ := pure_at a L D hd y hy
  obtain ⟨k,hk⟩ := all i
  have kn : k ≠ 0 := by
    intro z
    obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ gn
    obtain ⟨v,rfl⟩ := sur r
    have b := hk v
    rw [dotProduct_comm,hr,z,zero_mul] at b
    exact one_ne_zero b
  have eq := hk (E.symm y)
  rw [show rowMap D (a.V i) (E.symm y) = y from E.apply_symm_apply y] at eq
  exact (mul_eq_zero.mp (eq.symm.trans ge)).resolve_left kn

end
end Rank334

#print axioms Rank334.forced_skew
