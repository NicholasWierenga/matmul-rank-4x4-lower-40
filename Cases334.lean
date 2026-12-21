module

public import Full334

@[expose] public section

/-! A nonzero compatible map cannot have all its evaluations through
the individual multiplier functionals. Thus e = 6 rules out z = 4. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem lift_product (n : Normal a η) (D : Col K)
    (kill : ∀ i u, word a η u i = 0 → a.V i *ᵥ D u = 0) (g : P K) :
    ∃ b : I → K, ∀ u, a.toCoefficients.beta (vecMulVec (D u) g) = word a η u * b := by
  obtain ⟨v,hv⟩ := word_one a η n
  refine ⟨a.toCoefficients.beta (vecMulVec (D v) g),?_⟩
  intro u
  funext i
  let c := word a η u i
  have he : word a η (u-c • v) i = 0 := by
    rw [map_sub,map_smul,Pi.sub_apply,hv,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    exact sub_self _
  have h := kill i _ he
  rw [map_sub,map_smul,mulVec_sub,mulVec_smul,sub_eq_zero] at h
  change trace (a.V i * vecMulVec (D u) g) = c * trace (a.V i * vecMulVec (D v) g)
  rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,h,smul_dotProduct,smul_eq_mul]

theorem no_kill (n : Normal a η) (D : Col K) (inj : Function.Injective D)
    (kill : ∀ i u, word a η u i = 0 → a.V i *ᵥ D u = 0) : False := by
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ n.nonzero
  obtain ⟨b,hb⟩ := lift_product a η n D kill g
  let u : P K := Pi.single 0 1
  let v : P K := Pi.single 1 1
  have he : vecMulVec (D v) g * vecMulVec η u = vecMulVec (D u) g * vecMulVec η v := by
    apply a.rotate.rotate.mul_eq_of_beta_mul_gamma_eq
    change word a η u * a.toCoefficients.beta (vecMulVec (D v) g) =
      word a η v * a.toCoefficients.beta (vecMulVec (D u) g)
    rw [hb,hb,mul_left_comm]
  rw [vecMulVec_mul,vecMulVec_mul,vecMul_vecMulVec,vecMul_vecMulVec,hg,one_smul,one_smul] at he
  have dv : D v = 0 := by
    funext i
    have h := congrArg (fun A => A i 0) he
    simpa [vecMulVec,u,v] using h
  have vz := inj (dv.trans (map_zero D).symm)
  have impossible := congrFun vz 1
  simp [v] at impossible

theorem exclude_six_four [IsAlgClosed K] (w : Window a η)
    (he : finrank K (E a η) = 6) (hz : finrank K (Z a η) = 4) : False := by
  have d := compatible_two a η w he (by omega)
  have hn : compatible a η ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨D,hd,dn⟩ := (compatible a η).ne_bot_iff.mp hn
  exact no_kill a η w.toNormal D (compatible_injective a η w he D hd dn)
    (label_zero a η w he hz D hd)

theorem cases [IsAlgClosed K] (w : Window a η) :
    (finrank K (Z a η) = 2 ∧ finrank K (D a η) = 6 ∧ finrank K (E a η) = 6) ∨
    (finrank K (Z a η) = 3 ∧ 5 ≤ finrank K (D a η) ∧ finrank K (E a η) ≤ 6) ∨
    (finrank K (Z a η) = 4 ∧ 4 ≤ finrank K (D a η) ∧ finrank K (E a η) ≤ 5) := by
  have h : finrank K (E a η) ≠ 6 ∨ finrank K (Z a η) ≠ 4 := by
    by_cases t : finrank K (E a η) = 6
    · exact Or.inr (exclude_six_four a η w t)
    · exact Or.inl t
  have l := w.low
  have ll := w.zlow
  have u := w.zhigh
  have d := w.de
  have e := w.ehigh
  by_cases t : finrank K (Z a η) = 2
  · exact Or.inl ⟨t,by omega,by omega⟩
  right
  by_cases r : finrank K (Z a η) = 3
  · exact Or.inl ⟨r,by omega,e⟩
  exact Or.inr ⟨by omega,w.dlow,by omega⟩

end
end Rank334

#print axioms Rank334.cases
