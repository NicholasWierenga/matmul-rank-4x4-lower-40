module

public import FiniteValues
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section

/-! Regularity can be checked after applying all field-valued
characters. On an affine chart of a projective family, an algebraic
expression then has a denominator that is a power of the chart
coordinate. -/
namespace Length39.Charts
open Module
noncomputable section
variable {K X I : Type*} [Field K]

/-- Local expressions suffice in any finitely generated algebra
of scalar-valued functions over an algebraically closed field. -/
theorem regular [IsAlgClosed K] (R : Subalgebra K (X → K)) [Algebra.FiniteType K R]
    (g : X → K) (cover : ∀ φ : R →ₐ[K] K, ∃ d : R, φ d ≠ 0 ∧ d.val*g ∈ R) : g ∈ R := by
  let J : Ideal R :=
    { carrier := {d : R | d.val*g ∈ R}
      zero_mem' := by change (0 : X → K)*g ∈ R; rw [zero_mul];exact R.zero_mem
      add_mem' := by
        intro s t hs ht
        change (s.val+t.val)*g ∈ R
        rw [add_mul]
        exact R.add_mem hs ht
      smul_mem' := by
        intro r s hs
        change r.val * s.val * g ∈ R
        rw [mul_assoc]
        exact R.mul_mem r.property hs }
  suffices J = ⊤ by
    have h : (1 : X → K)*g ∈ R := (show (1:R) ∈ J by rw [this];trivial)
    rwa [one_mul] at h
  by_contra bad
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal J bad
  let _ : M.IsMaximal := hM
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  let _ : Module.Finite K (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ M)
  let ψ : (R ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  obtain ⟨d,ne,good⟩ := cover (ψ.comp (Ideal.Quotient.mkₐ K M))
  apply ne
  change ψ (Ideal.Quotient.mk M d) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le good),map_zero]

abbrev Patch (h : X → K) := {x : X // h x ≠ 0}

def normalized (h f : X → K) : Patch h → K := fun x => f x.val / h x.val

def chart (K : Type*) [Field K] (m : I → X → K) (h : X → K) :=
  Algebra.adjoin K (Set.range (fun i => normalized h (m i)))

instance [Finite I] (m : I → X → K) (h : X → K) :
    Algebra.FiniteType K (chart K m h) :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

theorem normal_mem (m : I → X → K) (h : X → K) (i : I) :
    normalized h (m i) ∈ chart K m h :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem clear (m : I → X → K) (h : X → K)
    (live : h ∈ Submodule.span K (Set.range m))
    (g : X → K) (reg : (fun x : Patch h => g x.val) ∈ chart K m h) :
    ∃ n : ℕ, h^n * g ∈ (Submodule.span K (Set.range m))^n := by
  let A := Submodule.span K (Set.range m)
  have lift (f : Patch h → K) (hf : f ∈ chart K m h) :
      ∃ n : ℕ, ∃ p ∈ A^n, ∀ x : Patch h, p x.val = h x.val ^ n * f x := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨i,rfl⟩ := hf
      refine ⟨1,m i,by rw [pow_one];exact Submodule.subset_span (Set.mem_range_self _),?_⟩
      intro x
      change m i x.val = h x.val ^ 1 * (m i x.val / h x.val)
      rw [pow_one,mul_div_cancel₀ _ x.property]
    | algebraMap c =>
      refine ⟨0,algebraMap K (X → K) c,by rw [pow_zero];exact Submodule.algebraMap_mem _,?_⟩
      intro x
      rw [pow_zero,one_mul]
      rfl
    | add f t _ _ ih it =>
      obtain ⟨n,p,hp,ep⟩ := ih
      obtain ⟨k,q,hq,eq⟩ := it
      refine ⟨n+k,p*h^k + h^n*q,?_,?_⟩
      · rw [pow_add]
        exact Submodule.add_mem _ (Submodule.mul_mem_mul hp (Submodule.pow_mem_pow A live _))
          (Submodule.mul_mem_mul (Submodule.pow_mem_pow A live _) hq)
      intro x
      simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,ep,eq,pow_add]
      ring
    | mul f t _ _ ih it =>
      obtain ⟨n,p,hp,ep⟩ := ih
      obtain ⟨k,q,hq,eq⟩ := it
      refine ⟨n+k,p*q,by rw [pow_add];exact Submodule.mul_mem_mul hp hq,?_⟩
      intro x
      simp only [Pi.mul_apply,ep,eq,pow_add]
      ring
  obtain ⟨n,p,hp,ep⟩ := lift _ reg
  have eq : h^(n+1)*g = p*h := by
    funext x
    simp only [Pi.mul_apply,Pi.pow_apply,pow_succ]
    by_cases e : h x = 0
    · rw [e,mul_zero,zero_mul,mul_zero]
    have hx : p x = h x^n * g x := ep ⟨x,e⟩
    rw [hx,mul_right_comm]
  exact ⟨n+1,by rw [eq,pow_succ];exact Submodule.mul_mem_mul hp live⟩

end
end Length39.Charts
