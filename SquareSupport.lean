module

public import Rectangular32

@[expose] public section

/-! At length 38 a fixed line can carry two column labels and a
plane can carry six. Independent supports of size at most twelve
carry at most one test. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


theorem line_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 38) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 1)
    (cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 2 := by
  obtain ⟨c,core,η,hη,hF,_⟩ := a.exists_normalized_hyperplane_with_columns hn (by decide)
  have h1 := core.one_mem
  rw [hF] at h1
  have hG : ∀ i ∈ G, ((a.rescale c).U i).transpose ∈ matricesInto (S := Fin 4) L := by
    intro i hi
    change (((c i)⁻¹ : Kˣ).val • a.U i).transpose ∈ _
    rw [transpose_smul]
    exact Submodule.smul_mem _ _ (cols i hi)
  have h := (supported_zero (a.rescale c) η hη h1 L G hG hL (r := 32) Rank39.rectangular_three
    (by omega)).2
  omega

theorem row_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 38) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 1)
    (rows : ∀ i ∈ G, a.V i ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 2 := by
  have hn' : a.rotate.reflect.toCoefficients.NonzeroTerms := by
    intro i
    change (a.V i).transpose ≠ 0 ∧ (a.U i).transpose ≠ 0 ∧ (a.W i).transpose ≠ 0
    exact ⟨fun h => (hn i).2.1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).2.2 (transpose_injective (h.trans transpose_zero.symm))⟩
  exact line_count a.rotate.reflect hn' hr G L hL rows


theorem plane_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 38) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 2)
    (cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 6 := by
  obtain ⟨c,core,η,hη,hF,_⟩ := a.exists_normalized_hyperplane_with_columns hn (by decide)
  have h1 := core.one_mem
  rw [hF] at h1
  have hG : ∀ i ∈ G, ((a.rescale c).U i).transpose ∈ matricesInto (S := Fin 4) L := by
    intro i hi
    change (((c i)⁻¹ : Kˣ).val • a.U i).transpose ∈ _
    rw [transpose_smul]
    exact Submodule.smul_mem _ _ (cols i hi)
  have lo := external (a.rescale c) L G hG hL (r := 26) at_two
  have hi := (a.rescale c).supportedTests_internal_budget_of_hyperplane G η hη h1
  have cap := (a.rescale c).supportedTests_capacity L G hG
  rw [hL] at cap
  rw [Fintype.card_fin] at hi
  omega

theorem row_plane [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 38) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 2)
    (rows : ∀ i ∈ G, a.V i ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 6 := by
  have hn' : a.rotate.reflect.toCoefficients.NonzeroTerms := by
    intro i
    change (a.V i).transpose ≠ 0 ∧ (a.U i).transpose ≠ 0 ∧ (a.W i).transpose ≠ 0
    exact ⟨fun h => (hn i).2.1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).2.2 (transpose_injective (h.trans transpose_zero.symm))⟩
  exact plane_count a.rotate.reflect hn' hr G L hL rows



theorem test_mass (G : Set I) (C : M4 K) (hc : C ∈ a.toCoefficients.supportedTests G) :
    4 * finrank K C.vecMulLinear.range ≤ G.ncard := by
  let S := a.toCoefficients.supportedTestImage G
  have sub : C.vecMulLinear.range ≤ S :=
    le_iSup (fun D : a.toCoefficients.supportedTests G => D.val.vecMulLinear.range) ⟨C,hc⟩
  have hi := (a.supportedTestImage_mass G).trans (a.rotate.finrank_span_coefficients_le_ncard G)
  change Fintype.card (Fin 4) * finrank K S ≤ G.ncard at hi
  rw [Fintype.card_fin] at hi
  exact (Nat.mul_le_mul_left _ (Submodule.finrank_mono sub)).trans hi

theorem active_rows (G : Set I) (ind : LinearIndepOn K a.U G) (C : M4 K)
    (hc : C ∈ a.toCoefficients.supportedTests G) (i : I)
    (hi : a.toCoefficients.gamma C i ≠ 0) :
    a.V i ∈ matricesInto (S := Fin 4) C.vecMulLinear.range := by
  have mem : i ∈ G := by
    by_contra h
    exact hi ((Coefficients.mem_supportedTests _ _ _).mp hc i h)
  have kill (x : V K) (h : C *ᵥ x = 0) : a.V i *ᵥ x = 0 := by
    funext j
    have e := Rank38.test_pair a G ind ⟨C,hc⟩ 0 x x (Pi.single j 1)
      (show C *ᵥ x = (0 : M4 K) *ᵥ x by rw [h,zero_mulVec]) i mem
    change a.toCoefficients.beta (vecMulVec x (Pi.single j 1)) i *
      a.toCoefficients.gamma C i = _ * a.toCoefficients.gamma (0 : M4 K) i at e
    rw [map_zero,Pi.zero_apply,mul_zero] at e
    have z := (mul_eq_zero.mp e).resolve_right hi
    change trace (a.V i * vecMulVec x (Pi.single j 1)) = 0 at z
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_single,mul_one] at z
    exact z
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨y,rfl⟩
  rw [← coordinateOrthogonal_involutive C.vecMulLinear.range]
  intro x hx
  have h0 : C *ᵥ x = 0 := by
    funext j
    have e : (Pi.single j 1 ᵥ* C) ⬝ᵥ x = 0 := hx _ ⟨Pi.single j 1,rfl⟩
    rw [← dotProduct_mulVec,single_dotProduct,one_mul] at e
    exact e
  change x ⬝ᵥ (y ᵥ* a.V i) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,kill x h0,dotProduct_zero]

theorem test_full [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I ≤ 38)
    (G : Set I) (ind : LinearIndepOn K a.U G) (C : M4 K)
    (hc : C ∈ a.toCoefficients.supportedTests G) (cn : C ≠ 0) :
    12 ≤ {i | a.toCoefficients.gamma C i ≠ 0}.ncard := by
  let S := {i | a.toCoefficients.gamma C i ≠ 0}
  have h : C ∈ a.toCoefficients.supportedTests S := by
    rw [Coefficients.mem_supportedTests]
    exact fun _ e => not_not.mp e
  have low := test_mass a S C h
  have pos := Rank38.test_support_size a S C h cn
  have rows : ∀ i ∈ S, a.V i ∈ matricesInto (S := Fin 4) C.vecMulLinear.range :=
    active_rows a G ind C hc
  have dim : 0 < finrank K C.vecMulLinear.range := by
    by_contra! e
    have z := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero e))
    exact cn (rowLinearEquiv.injective (by rw [rowLinearEquiv_apply,map_zero];exact z))
  change 12 ≤ S.ncard
  by_cases hl : finrank K C.vecMulLinear.range = 1
  · have cap := row_count a hn hr S _ hl rows
    omega
  by_cases hp : finrank K C.vecMulLinear.range = 2
  · have cap := row_plane a hn hr S _ hp rows
    omega
  omega

theorem sparse_support [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I ≤ 38)
    (G : Set I) (ind : LinearIndepOn K a.U G) (size : G.ncard ≤ 12) :
    finrank K (a.toCoefficients.supportedTests G) ≤ 1 := by
  by_contra! big
  let X := a.toCoefficients.supportedTests G
  have pos : 1 ≤ finrank K X := by unfold X;omega
  obtain ⟨D,hd,dn⟩ := X.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  have gp := Rank38.test_support_size a G D hd dn
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.ncard ≠ 0)
  let T := ((LinearMap.proj i).comp a.toCoefficients.gamma).domRestrict X
  have hk : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self];exact big)
  obtain ⟨C,hc,h0⟩ := T.ker.ne_bot_iff.mp hk
  let S := {j | a.toCoefficients.gamma C.val j ≠ 0}
  have lower : 12 ≤ S.ncard := test_full a hn hr G ind C.val C.property
    (fun e => h0 (Subtype.ext e))
  have sub : S ⊆ G := fun j hj =>
    by_contra (fun e => hj ((Coefficients.mem_supportedTests _ _ _).mp C.property j e))
  have out : i ∉ S := fun h => h hc
  have lt := Set.ncard_lt_ncard (show S ⊂ G from ⟨sub,fun h => out (h hi)⟩)
  omega

end
end Square39
