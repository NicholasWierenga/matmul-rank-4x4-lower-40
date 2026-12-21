module

public import GroupBound

@[expose] public section

/-! Sum the point-word budgets over the fibers of a diagonal
multiplier space. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (M Q E : Submodule K (I → K))

theorem count_by_groups {J : Type*} [Fintype J] (g : I → J)
    (cap : ∀ j, 4 * finrank K (a.toCoefficients.supportedTests {i | g i = j}) ≤
      {i | g i = j}.ncard)
    (cover : ∀ w ∈ E, IsPointWord Q w →
      ∃ j, ∃ C ∈ a.toCoefficients.supportedTests {i | g i = j}, a.toCoefficients.gamma C = w)
    (one : (1 : I → K) ∈ Q) (hinv : Q*E ≤ E) : 4 * finrank K E ≤ Fintype.card I := by
  classical
  let F := fun j => a.toCoefficients.supportedTests {i | g i = j}
  let T : ((j : J) → F j) →ₗ[K] (I → K) :=
    ∑ j, a.toCoefficients.gamma.comp ((F j).subtype.comp (LinearMap.proj j))
  have sub : E ≤ T.range := by
    apply invariant_le_of_pointWords _ _ _ one (le_antisymm hinv (le_mul_of_one_mem _ _ one))
    intro w hw p
    obtain ⟨j,C,hc,e⟩ := cover w hw p
    refine ⟨Pi.single j (⟨C,hc⟩ : F j),?_⟩
    unfold T
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_same]
      exact e
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
  have small := (Submodule.finrank_mono sub).trans T.finrank_range_le
  rw [Module.finrank_pi_fintype] at small
  apply (Nat.mul_le_mul_left 4 small).trans
  rw [Finset.mul_sum]
  have sum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at sum
  rw [sum]
  apply Finset.sum_le_sum
  intro j _
  have h := cap j
  have eq : {i | g i = j} = ↑(Finset.univ.filter fun i => g i = j) := by ext; simp
  rw [← Set.ncard_coe_finset,← eq]
  exact h

variable (η : V K) (J : Chart K) (R : Test K) (f : V K)

theorem point_budget [Infinite K] (rd : Rank38.Ready a η J R f) (hr : Fintype.card I = 38)
    (sub : M ≤ M3 a η J) (dim : finrank K M = 2)
    (v : I → K) (vn : ∀ i, v i ≠ 0)
    (eq : Q = M.map (LinearMap.mulLeft K v))
    (one : (1 : I → K) ∈ Q) (hinv : Q*E ≤ E) (inN : E ≤ a.toCoefficients.gamma.range) :
    4 * finrank K E ≤ Fintype.card I := by
  classical
  let y := Rank38.label Q
  let L := Set.range y
  let _ : Fintype L := (Set.finite_range y).fintype
  let g : I → L := fun i => ⟨y i,Set.mem_range_self i⟩
  apply count_by_groups a Q E g _ _ one hinv
  · intro l
    obtain ⟨i,hi⟩ := l.property
    let T := (LinearMap.proj i : (I → K) →ₗ[K] K).domRestrict M
    have hk : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self,dim];decide)
    obtain ⟨x,hx,hn⟩ := T.ker.ne_bot_iff.mp hk
    apply group_count a η J R rd.core rd.nonzero hr _ x.val (sub x.property)
      (fun e => hn (Subtype.ext e))
    intro j hj
    have e : y j = y i := (show y j = l.val from congrArg Subtype.val hj).trans hi.symm
    have mem : v*x.val ∈ Q := eq.ge ⟨x.val,x.property,rfl⟩
    have h : v j * x.val j = v i * x.val i := congrFun e ⟨_,mem⟩
    rw [show x.val i = 0 from hx,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (vn j)
  · intro w hw hpt
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hpt.1
    obtain ⟨C,hc⟩ := inN hw
    refine ⟨g i,C,?_,hc⟩
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro j hj
    rw [hc]
    by_contra hn
    apply hj
    apply Subtype.ext
    funext x
    exact (isPointWord_iff_constant_on_support Q w).mp hpt |>.2 x.val x.property j i hn hi

end
end Square39
