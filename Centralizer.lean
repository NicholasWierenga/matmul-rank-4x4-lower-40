module

public import FourFull

@[expose] public section

/-! A four-dimensional linear family of rank at least two cannot
commute with a distinguished pair as above. The values modulo
the forbidden hyperplane identify the family with the dual. -/
namespace Five39
open Module Rank38
noncomputable section
variable {K X : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X] [Nontrivial X]
variable (A B : End K X) (R : Submodule K X) (avoid : Avoids A B R)
variable (comm : ∀ x, A (B x) = B (A x))

omit [Nontrivial X] [IsAlgClosed K] in
theorem hyper_form (dim : finrank K R + 1 = finrank K X) :
    ∃ χ : Dual K X, χ.ker = R := by
  have ne : ¬ (⊤ : Submodule K X) ≤ R := by
    intro h
    have d := Submodule.finrank_mono h
    rw [finrank_top] at d
    omega
  obtain ⟨x,_,out⟩ := Set.not_subset.mp ne
  obtain ⟨χ,hn,inc⟩ := Submodule.exists_le_ker_of_notMem out
  have nz : χ ≠ 0 := fun e => hn (by rw [e];rfl)
  have d := Dual.finrank_ker_add_one_of_ne_zero nz
  exact ⟨χ,(Submodule.eq_of_le_of_finrank_le inc (by omega)).symm⟩

variable (χ : Dual K X) (ker : χ.ker = R)
include avoid comm ker

omit [Nontrivial X] in
theorem central_eigen (T : End K X) (ta : ∀ x, A (T x) = T (A x))
    (tb : ∀ x, B (T x) = T (B x)) (D : End K X)
    (da : ∀ x, A (D x) = D (A x)) (db : ∀ x, B (D x) = D (B x))
    (c : K) (ev : ∀ x, χ (D (T x)) = c • χ (T x)) :
    ∀ x, D (T x) = c • T x := by
  have zero : D.comp T - c • T = 0 := by
    apply central_zero A B R avoid comm
    · intro x
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
        map_sub,map_smul,da,ta]
    · intro x
      simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
        map_sub,map_smul,db,tb]
    intro x
    rw [← ker,LinearMap.mem_ker]
    change χ (D (T x) - c • T x) = 0
    rw [map_sub,map_smul,ev,sub_self]
  exact fun x => sub_eq_zero.mp (DFunLike.congr_fun zero x)

theorem central_small (P : X →ₗ[K] End K X)
    (pa : ∀ v x, A (P v x) = P v (A x))
    (pb : ∀ v x, B (P v x) = P v (B x))
    (wide : ∀ v, v ≠ 0 → 2 ≤ finrank K (P v).range) : False := by
  let E : X →ₗ[K] Dual K X :=
    { toFun := fun v => χ.comp (P v)
      map_add' := by intro v w;rw [map_add,LinearMap.comp_add]
      map_smul' := by intro c v;rw [map_smul,LinearMap.comp_smul];rfl }
  have inj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v e
    have zero := central_zero A B R avoid comm (P v) (pa v) (pb v)
      (fun x => ker.le (show χ (P v x) = 0 from DFunLike.congr_fun e x))
    by_contra vn
    have h := wide _ vn
    rw [zero,LinearMap.range_zero,finrank_bot] at h
    contradiction
  have onto : Function.Surjective E :=
    (LinearEquiv.ofInjectiveOfFinrankEq E inj (by simp)).surjective
  have eq (φ : Dual K X) : A.dualMap (B.dualMap φ) = B.dualMap (A.dualMap φ) :=
    LinearMap.ext (fun x => congrArg φ (comm x).symm)
  obtain ⟨φ,c,d,nz,ha,hb⟩ := eigen_commuting A.dualMap B.dualMap eq
  obtain ⟨v,rfl⟩ := onto φ
  have ae : ∀ x, A (P v x) = c • P v x := by
    apply central_eigen A B R avoid comm χ ker _ (pa v) (pb v) A (fun _ => rfl)
      (fun y => (comm y).symm)
    intro x
    rw [pa]
    exact DFunLike.congr_fun ha x
  have be : ∀ x, B (P v x) = d • P v x := by
    apply central_eigen A B R avoid comm χ ker _ (pa v) (pb v) B comm (fun _ => rfl)
    intro x
    rw [pb]
    exact DFunLike.congr_fun hb x
  let ψ := χ.domRestrict (P v).range
  have test : Function.Injective ψ := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨_,⟨x,rfl⟩⟩ h
    exact Subtype.ext (avoid _ (ker.le h) _ _ (ae x) (be x))
  have hi := (wide _ (fun e => nz (by rw [e,map_zero]))).trans
    (LinearMap.finrank_le_finrank_of_injective test)
  simp at hi

end
end Five39
