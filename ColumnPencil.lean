module

public import ColumnFactor

@[expose] public section

/-! The one-dimensional alternative violates the crossed product
rank bound. Thus the column family contains a regular pencil. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

theorem restricted_cost (one : (1 : I → K) ∈ M3 a η J) (D : ColMap K)
    (inj : Function.Injective D)
    (kill : ∀ i u, word a η J u i = 0 → a.V i *ᵥ D u = 0) :
    48 ≤ Fintype.card I := by
  obtain ⟨u₀,h₀⟩ := one
  let m := word a η J
  let e (j : Fin 3) : P3 K := Pi.single j 1
  have fold (i : I) (u : P3 K) :
      a.V i *ᵥ D u = m u i • (a.V i *ᵥ D u₀) := by
    have hz : m (u-m u i • u₀) i = 0 := by
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show m u₀ = 1 from h₀,
        Pi.one_apply,mul_one,sub_self]
    have h := kill i _ hz
    rwa [map_sub,map_smul,mulVec_sub,mulVec_smul,sub_eq_zero] at h
  let g : (Fin 3 → M4 K) →ₗ[K] (I → K) :=
    LinearMap.pi fun i => ∑ j, m (e j) i •
      ((LinearMap.proj i).comp (a.toCoefficients.alpha.comp (LinearMap.proj j)))
  have read (A : Fin 3 → M4 K) (i : I) :
      g A i = ∑ j, m (e j) i * trace (a.U i * A j) := by
    simp [g,LinearMap.sum_apply,Coefficients.alpha,traceCoordinates]
  have gi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro A hA
    have test (y : V K) : (∑ j, vecMulVec (D (e j)) y * A j) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => a.exact_formula (A j) (vecMulVec (D (e j)) y)) ?_
      simp only [Coefficients.evaluate,mul_vecMulVec,trace_vecMulVec]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      have he : (∑ j, trace (a.U i * A j) * ((a.V i *ᵥ D (e j)) ⬝ᵥ y)) =
          g A i * ((a.V i *ᵥ D u₀) ⬝ᵥ y) := by
        rw [read,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [fold,smul_dotProduct,smul_eq_mul]
        ring
      rw [he,hA,Pi.zero_apply,zero_mul,zero_smul]
    ext j r q
    let y : V K := Pi.single r 1
    let v : P3 K := fun j => (y ᵥ* A j) q
    have hv : v = ∑ j, v j • e j := by
      funext i
      simp [Finset.sum_apply,e,Pi.single_apply]
    have hz : D v = 0 := by
      have he := test y
      simp_rw [vecMulVec_mul] at he
      conv_lhs => rw [hv,map_sum]
      funext i
      simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      have t := congrArg (fun X : M4 K => X i q) he
      simp only [Matrix.sum_apply,vecMulVec,Matrix.of_apply,Matrix.zero_apply] at t
      simpa only [v,mul_comm] using t
    have vz := inj (hz.trans (map_zero D).symm)
    simpa [v,y] using congrFun vz j
  have le := LinearMap.finrank_le_finrank_of_injective gi
  simpa [M4,Module.finrank_pi_fintype,Module.finrank_matrix] using le

def two_regular (D E : ColMap K) : Prop :=
  ∀ c d : K, c ≠ 0 ∨ d ≠ 0 → Function.Injective (c • D + d • E)

theorem column_pencil (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) = 3)
    (onto : ontoRows a η J) :
    ∃ z w x y, two_regular (column a η J z x) (column a η J w y) := by
  obtain ⟨z,x,hn⟩ := any_column a η J R fr hz
  let D := column a η J z x
  have ok := column_compatible a η J fr.hη z x
  have ex : ∃ w y, column a η J w y ∉ Submodule.span K {D} := by
    by_contra! h
    have hi := injective_compatible a η J onto D ok hn
    have le := restricted_cost a η J fr.h1 D hi (kills_columns a η J R fr hz D hi h)
    omega
  obtain ⟨w,y,hy⟩ := ex
  refine ⟨z,w,x,y,?_⟩
  intro c d cd
  apply injective_compatible _ _ _ onto _
    (sum_compatible _ _ _ _ _ ok (column_compatible _ _ _ fr.hη w y) c d)
  intro zero
  by_cases hd : d = 0
  · rw [hd,zero_smul,add_zero] at zero
    exact smul_ne_zero (cd.resolve_right (not_not.mpr hd)) hn zero
  apply hy
  apply (Submodule.smul_mem_iff _ hd).mp
  rw [eq_neg_of_add_eq_zero_right zero]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

end
end Square39
