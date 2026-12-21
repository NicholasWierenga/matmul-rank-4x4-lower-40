module

public import NoModule39

@[expose] public section

/-! On a group annihilated by a nonzero projected row, all
supported tests have columns in a fixed line. Each independent
test costs at least four labels. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

omit [Fintype I] in
theorem one_row (F : Submodule K (V K)) (h : finrank K F ≤ 1) :
    ∃ x : V K, ∀ y ∈ F, x ⬝ᵥ y = 0 → y = 0 := by
  by_cases e : F = ⊥
  · rw [e]
    exact ⟨0,fun _ hy _ => hy⟩
  obtain ⟨v,hv,hn⟩ := F.ne_bot_iff.mp e
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ hn
  have eq : Submodule.span K {v} = F :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      (by rw [finrank_span_singleton hn]; exact h)
  refine ⟨x,?_⟩
  intro y hy hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge hy)
  rw [dotProduct_smul,hx,smul_eq_mul,mul_one] at hz
  rw [hz,zero_smul]

theorem single_core (G : Set I) (hg : finrank K (groupCore a G) ≤ 1) :
    finrank K (a.toCoefficients.supportedTests G) ≤
      finrank K (a.toCoefficients.supportedTestImage G) := by
  obtain ⟨x,hx⟩ := one_row _ hg
  let T := (vecMulBilin K K x).domRestrict (a.toCoefficients.supportedTests G)
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C e
    have he : x ᵥ* C.val = 0 := e
    have all (z : V K) : C.val *ᵥ z = 0 := by
      apply hx
      · intro y
        rw [← Matrix.mul_vecMulVec]
        apply a.mul_mem_span_of_gamma_supported
        exact (Coefficients.mem_supportedTests _ _ _).mp C.property
      · rw [dotProduct_mulVec,he,zero_dotProduct]
    apply Subtype.ext
    ext i j
    simpa using congrFun (all (Pi.single j 1)) i
  have sub : T.range ≤ a.toCoefficients.supportedTestImage G := by
    rintro _ ⟨C,rfl⟩
    have h : C.val.vecMulLinear.range ≤ a.toCoefficients.supportedTestImage G :=
      le_iSup (fun D : a.toCoefficients.supportedTests G => D.val.vecMulLinear.range) C
    exact h ⟨x,rfl⟩
  have bound := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj hi] at bound

theorem group_count [Infinite K] (R : Test K) (fr : Frame a η J R)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (G : Set I) (x : I → K) (hx : x ∈ M3 a η J) (xn : x ≠ 0)
    (hz : ∀ i ∈ G, x i = 0) :
    4 * finrank K (a.toCoefficients.supportedTests G) ≤ G.ncard := by
  obtain ⟨u,rfl⟩ := hx
  have hu : u ≠ 0 := fun h => xn (by rw [h,map_zero])
  obtain ⟨_,cap⟩ := small_span a η J (rows_inj J R fr.hR) fr.hg G u hu hz
  have sub := core_le a η fr.hη G
  have small : finrank K (groupCore a G) ≤ 1 := by
    by_contra! high
    have dim := Submodule.finrank_mono sub
    have e := Submodule.eq_of_le_of_finrank_le sub (by omega)
    have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) (groupCore a G) := by
      intro i hi
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨y,rfl⟩
      rw [vecMulLinear_apply,vecMul_transpose]
      have hp : pts a η i ∈ groupCore a G := e.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
      exact fr.hgen G i hi hp y
    have gl : 1 ≤ finrank K (groupCore a G) := by omega
    have gh : finrank K (groupCore a G) ≤ 3 := by omega
    have bound := no_module a hn hr.le (groupCore a G) gl gh G cols
    have le := Submodule.finrank_mono
      (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (groupCore a G) le_rfl)
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
    exact bound.not_ge le
  have hi := a.supportedTests_internal_budget_of_hyperplane G η fr.hη (M_sub a η J fr.h1)
  rw [Fintype.card_fin] at hi
  have max := single_core a G small
  omega

end
end Square39
