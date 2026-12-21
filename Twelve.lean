module

public import MaxRows

@[expose] public section

/-! Twelve independent first labels have evaluations spanning
all four dimensions at the chosen column. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


theorem twelve [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (η : V K) (mx : Maximal a η) (G : Set I) (d : 12 ≤ finrank K (labelsGroup a G)) :
    evaluated a η G = ⊤ := by
  classical
  by_contra bad
  have low (x : V K) : finrank K (onGroup a G x).range ≤ 3 := by
    have hi := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
    rw [finrank_top,show finrank K (V K) = 4 by simp [V],← group_range] at hi
    exact (mx G x).trans (Nat.le_of_lt_succ hi)
  let e : Fin 4 → V K := fun i => Pi.single i 1
  let Y := fun i => (onGroup a G (e i)).range
  let X := labelsGroup a G
  let T : X →ₗ[K] ((i : Fin 4) → Y i) :=
    LinearMap.pi fun i => (onGroup a G (e i)).rangeRestrict
  have ti : Function.Injective T := by
    intro p q h
    apply Subtype.ext
    ext i j
    have he : p.val *ᵥ e j = q.val *ᵥ e j := congrArg Subtype.val (congrFun h j)
    simpa [e] using congrFun he i
  have cap : finrank K ((i : Fin 4) → Y i) ≤ 12 := by
    rw [finrank_pi_fintype]
    exact (Finset.sum_le_sum (fun i _ => low (e i))).trans_eq (by simp)
  have ts : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj ti]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective ti) (cap.trans d)
  let W := (onGroup a G 1).range
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) W := by
    intro i hi
    let x : X := ⟨a.U i,Submodule.subset_span ⟨i,hi,rfl⟩⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨b,rfl⟩
    let z := fun j => b j • (T x j)
    obtain ⟨q,hq⟩ := ts z
    refine ⟨q,?_⟩
    change q.val *ᵥ (1 : V K) = b ᵥ* (a.U i).transpose
    rw [vecMul_transpose]
    funext l
    rw [mulVec,mulVec,dotProduct,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have h : q.val *ᵥ e j = b j • (a.U i *ᵥ e j) := congrArg Subtype.val (congrFun hq j)
    simpa [e,mul_comm] using congrFun h l
  have nz : 1 ≤ finrank K W := by
    by_contra! e
    have h0 : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have empty : G = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      have kill := (mem_matricesInto _ _).mp (cols i hi)
      rw [h0] at kill
      have eq := LinearMap.range_eq_bot.mp (le_bot_iff.mp kill)
      apply (hn i).1
      apply transpose_injective
      apply rowLinearEquiv.injective
      rw [rowLinearEquiv_apply,eq,transpose_zero,map_zero]
    rw [labelsGroup,empty,Set.image_empty,Submodule.span_empty,finrank_bot] at d
    omega
  have le : finrank K W ≤ 3 := low 1
  have high : finrank K (labelsGroup a G) < 4*finrank K W := no_module a hn hr.le W nz le G cols
  omega

end
end Five39
