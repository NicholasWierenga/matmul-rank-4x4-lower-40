module

public import EightForcesSeven

@[expose] public section

/-! Choose a basis of the four-dimensional multiplier code
dual to four independent evaluation labels. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M B : Submodule K (I → K)}

structure FourLabels (M : Submodule K (I → K)) where
  i : Fin 4 → I
  w : Fin 4 → I → K
  mem : ∀ j, w j ∈ M
  eval : ∀ j k, w j (i k) = if k = j then 1 else 0
  sum : w 0 + w 1 + w 2 + w 3 = 1
  span : ∀ m ∈ M, ∃ a b c d : K,
    m = a • w 0 + b • w 1 + c • w 2 + d • w 3

theorem labels (hm : finrank K M = 4) (one : (1 : I → K) ∈ M) :
    Nonempty (FourLabels M) := by
  classical
  obtain ⟨A,_,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K (coordinateEval M)) (Set.empty_subset Set.univ)
  have top : coordinateEvalSpan M A = ⊤ := by
    apply top_unique
    rw [← coordinateEvalSpan_univ M]
    exact Submodule.span_le.mpr hs
  have size : Fintype.card A = 4 := by
    have e := congrArg (fun L : Submodule K (Dual K M) => finrank K L) top
    change finrank K (coordinateEvalSpan M A) = finrank K ↥(⊤ : Submodule K (Dual K M)) at e
    rw [coordinateEvalSpan,Set.image_eq_range,finrank_span_eq_card
      (show LinearIndependent K (fun i : A => coordinateEval M i.val) from hi),
      finrank_top,Subspace.dual_finrank_eq,hm] at e
    exact e
  let L := (Fintype.equivFinOfCardEq size).symm
  let i : Fin 4 → I := fun j => (L j).val
  let p : M →ₗ[K] V K := LinearMap.pi (fun j => coordinateEval M (i j))
  have inj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro m h
    have e : m ∈ (coordinateEvalSpan M A).dualCoannihilator := by
      apply (mem_coordinateEvalSpan_coannihilator _ _ _).mpr
      intro x hx
      obtain ⟨j,hj⟩ := L.surjective ⟨x,hx⟩
      rw [← show i j = x from congrArg Subtype.val hj]
      exact congrFun h j
    rw [top,Submodule.dualCoannihilator_top] at e
    exact e
  let E := LinearEquiv.ofInjectiveOfFinrankEq p inj (by rw [hm];simp [V])
  let w : Fin 4 → I → K := fun j => (E.symm (Pi.single j 1)).val
  have ev (j k : Fin 4) : w j (i k) = if k = j then 1 else 0 := by
    change E (E.symm (Pi.single j 1)) k = _
    rw [LinearEquiv.apply_symm_apply,Pi.single_apply]
  have recover (m : I → K) (h : m ∈ M) :
      m = m (i 0) • w 0 + m (i 1) • w 1 + m (i 2) • w 2 + m (i 3) • w 3 := by
    let y : M := m (i 0) • E.symm (Pi.single 0 1) + m (i 1) • E.symm (Pi.single 1 1)
      + m (i 2) • E.symm (Pi.single 2 1) + m (i 3) • E.symm (Pi.single 3 1)
    have e : (⟨m,h⟩ : M) = y := by
      apply inj
      funext j
      change m (i j) = (m (i 0) • w 0 + m (i 1) • w 1 + m (i 2) • w 2 + m (i 3) • w 3) (i j)
      fin_cases j <;> simp [ev]
    exact congrArg Subtype.val e
  refine ⟨⟨i,w,fun j => (E.symm (Pi.single j 1)).property,ev,?_,?_⟩⟩
  · simpa using (recover _ one).symm
  exact fun m h => ⟨_,_,_,_,recover m h⟩

end
end High39.Growth
