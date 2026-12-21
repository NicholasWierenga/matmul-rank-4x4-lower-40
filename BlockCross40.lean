module

public import FourValues40
public import Multiplicity39

@[expose] public section

/-! A crossed rank bound for second words supported on rank-one first coefficients. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {D E N : Submodule K (I → K)}
open scoped Classical

theorem crossed_section (sub : D ≤ a.toCoefficients.beta.range)
    (G : Set I) (supp : ∀ b ∈ D, ∀ i ∉ G, b i = 0)
    (rank : ∀ i ∈ G, (a.U i).rank ≤ 1) : 4 * finrank K D ≤ G.ncard := by
  choose x y he using fun i : G => exists_vecMulVec_of_rank_le_one (a.U i.val) (rank i.val i.property)
  let g : (Fin 4 → D) →ₗ[K] (G → K) :=
    LinearMap.pi fun i => ∑ j : Fin 4, x i j •
      ((coordinateEval D i.val).comp (LinearMap.proj j))
  have form (A : Fin 4 → D) (i : G) :
      g A i = ∑ j, x i j * (A j).val i.val := by
    simp [g,LinearMap.sum_apply,coordinateEval]
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro A hA
    choose B hB using fun j => sub (A j).property
    have zero (q : Fin 4) : (∑ j : Fin 4, B j * Matrix.single q j 1) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => a.exact_formula (Matrix.single q j 1) (B j)) ?_
      simp only [Coefficients.evaluate]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      change (∑ j : Fin 4, trace (a.U i * Matrix.single q j 1) * a.toCoefficients.beta (B j) i) • a.W i = 0
      simp_rw [hB]
      by_cases hi : i ∈ G
      · let k : G := ⟨i,hi⟩
        have tr (j : Fin 4) : trace (a.U i * Matrix.single q j 1) = x k j * y k q := by
          rw [← show vecMulVec (x k) (y k) = a.U i from he k]
          simp [trace,Matrix.mul_apply,Matrix.single_apply,vecMulVec,ite_and]
        have e : (∑ j, trace (a.U i * Matrix.single q j 1) * (A j).val i) = y k q * g A k := by
          rw [form,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [tr]
          change x k j * y k q * (A j).val i = y k q * (x k j * (A j).val i)
          ring
        rw [e,hA,Pi.zero_apply,mul_zero,zero_smul]
      simp [fun j => supp _ (A j).property _ hi]
    have vanish (j : Fin 4) : B j = 0 := by
      ext r q
      have h := congrArg (fun C : M4 K => C r j) (zero q)
      simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and] using h
    funext j
    apply Subtype.ext
    exact (hB j).symm.trans (by rw [vanish,map_zero];rfl)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype,Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at le
  simpa using le

theorem section_bound (p : Prepared a η)
    (base : B0 a η ≤ N) (sub : E ≤ N) (G : Set I)
    (dg : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 3) :
    finrank K (coordinateSection K E G) + 12 ≤ finrank K N := by
  let M := Rank344.M a η
  have dm : finrank K M = 4 := by
    unfold M
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ p.hη),Fintype.card_fin]
  have d := (coordinateRestriction M G).finrank_range_add_finrank_ker
  have ne : (coordinateRestriction M G).ker ≠ ⊥ := by
    change finrank K (coordinateRestriction M G).range ≤ 3 at dg
    intro h
    rw [h,finrank_bot] at d
    omega
  obtain ⟨m,hm,mn⟩ := Submodule.ne_bot_iff _ |>.mp ne
  let W := coordinateSection K E G
  have eq : (W ⊓ B0 a η : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨_,hg⟩ := mem_coordinateSection.mp hx.1
    have z : m.val * x = 0 := by
      funext j
      rw [Pi.mul_apply,Pi.zero_apply]
      by_cases hj : j ∈ G
      · rw [show m.val j = 0 from congrFun (LinearMap.mem_ker.mp hm) ⟨j,hj⟩,zero_mul]
      rw [hg j hj,mul_zero]
    exact (p.hnz _ m.property x hx.2 z).resolve_left (fun e => mn (Subtype.ext e))
  have cap := Submodule.finrank_mono (show W ⊔ B0 a η ≤ N from
    sup_le (inf_le_left.trans sub) base)
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (B0 a η)
  rw [eq,b_dim _ _ p.hη,finrank_bot] at h
  change finrank K W + 12 ≤ _
  omega


end
end Length39.Four
