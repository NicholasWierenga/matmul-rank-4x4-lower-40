module

public import Rank37

@[expose] public section

/-! An independent set of first coefficients with columns in F supports
strictly fewer than dim F independent tests in any length-37 scheme. -/
namespace Rank38
open Projection44 Matrix Module MMRank
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

theorem line_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 37) (G : Set I) (L : Submodule K (V K))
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
  have h := (supported_zero (a.rescale c) η hη h1 L G hG hL (r := 31) at_three
    (by omega)).2
  omega

theorem row_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 37) (G : Set I) (L : Submodule K (V K))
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

theorem test_support_size (G : Set I) (C : M4 K) (hc : C ∈ a.toCoefficients.supportedTests G)
    (hne : C ≠ 0) : 4 ≤ G.ncard := by
  let S := a.toCoefficients.supportedTestImage G
  have pos : 1 ≤ finrank K S := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    have sub : C.vecMulLinear.range ≤ S :=
      le_iSup (fun D : a.toCoefficients.supportedTests G => D.val.vecMulLinear.range) ⟨C,hc⟩
    rw [he] at sub
    apply hne
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,map_zero]
    exact LinearMap.range_eq_bot.mp (le_bot_iff.mp sub)
  have h := (a.supportedTestImage_mass G).trans (a.rotate.finrank_span_coefficients_le_ncard G)
  change Fintype.card (Fin 4) * finrank K S ≤ G.ncard at h
  rw [Fintype.card_fin] at h
  omega

theorem test_sum (G : Set I) (C : M4 K) (hc : C ∈ a.toCoefficients.supportedTests G)
    (B : M4 K) [DecidablePred (· ∈ G)] :
    (∑ j : G, (a.toCoefficients.beta B j * a.toCoefficients.gamma C j) • a.U j) = C*B := by
  have h : C*B = ∑ j, (a.toCoefficients.beta B j * a.toCoefficients.gamma C j) • a.U j :=
    a.rotate.exact_formula B C
  rw [h]
  symm
  apply Finset.sum_congr_set G _ _ (fun _ _ => rfl)
  intro j hj
  rw [(Coefficients.mem_supportedTests _ _ _).mp hc j hj,mul_zero,zero_smul]

theorem test_pair (G : Set I) (hi : LinearIndepOn K a.U G)
    (C D : a.toCoefficients.supportedTests G) (x y v : V K)
    (he : C.val *ᵥ x = D.val *ᵥ y) (i : I) (hg : i ∈ G) :
    a.toCoefficients.beta (vecMulVec x v) i * a.toCoefficients.gamma C.val i =
      a.toCoefficients.beta (vecMulVec y v) i * a.toCoefficients.gamma D.val i := by
  classical
  let l := fun j : G => a.toCoefficients.beta (vecMulVec x v) j * a.toCoefficients.gamma C.val j
  let r := fun j : G => a.toCoefficients.beta (vecMulVec y v) j * a.toCoefficients.gamma D.val j
  have hz : (∑ j : G, (l j - r j) • a.U j) = 0 := by
    simp only [l,r,sub_smul,Finset.sum_sub_distrib]
    rw [test_sum a G _ C.property,test_sum a G _ D.property,mul_vecMulVec,mul_vecMulVec,he,sub_self]
  have hli : LinearIndependent K (fun j : G => a.U j.val) := hi
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j => l j - r j) hz ⟨i,hg⟩)

theorem supported_inj (G : Set I) (hi : LinearIndepOn K a.U G) (s : V K)
    (hs : ∀ i, ∃ v, a.toCoefficients.beta (vecMulVec s v) i ≠ 0) :
    Function.Injective (((mulVecBilin K K).flip s).domRestrict (a.toCoefficients.supportedTests G)) := by
  intro C D he
  apply Subtype.ext
  apply a.gamma_injective
  funext i
  by_cases h : i ∈ G
  · obtain ⟨v,hv⟩ := hs i
    exact mul_left_cancel₀ hv (test_pair a G hi C D s s v he i h)
  rw [(Coefficients.mem_supportedTests _ _ _).mp C.property i h,
    (Coefficients.mem_supportedTests _ _ _).mp D.property i h]

theorem choose_on_kernel [Infinite K] (v : V K) :
    ∃ x ∈ coordinateHyperplane v, ∀ i, a.V i *ᵥ x = 0 →
      coordinateHyperplane v ≤ (a.V i).mulVecLin.ker := by
  classical
  let H := coordinateHyperplane v
  let T := {i : I // ¬H ≤ (a.V i).mulVecLin.ker}
  let F := fun i : T => (a.V i.val).mulVecLin.ker.comap H.subtype
  have hp (i : T) : F i ≠ ⊤ := by
    intro h
    apply i.property
    intro x hx
    exact (show (⟨x,hx⟩ : H) ∈ F i by rw [h]; trivial)
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hp
  refine ⟨x.val,x.property,?_⟩
  intro i h
  by_contra hn
  exact hx ⟨i,hn⟩ h

theorem strict_support [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 37)
    (F : Submodule K (V K)) (hf : 0 < finrank K F) (G : Set I)
    (cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F)
    (hi : LinearIndepOn K a.U G) :
    finrank K (a.toCoefficients.supportedTests G) < finrank K F := by
  classical
  by_contra! hlarge
  obtain ⟨s,hs⟩ := good_second a (fun i => (hn i).2.1)
  let T := a.toCoefficients.supportedTests G
  let r := fun t : V K => ((mulVecBilin K K).flip t).domRestrict T
  have ran (t) : (r t).range ≤ F := by
    rintro _ ⟨C,rfl⟩
    have hc := (mem_matricesInto _ _).mp (a.supportedTests_columns F G cols C)
    exact hc ⟨t,by rw [Matrix.vecMulLinear_apply,vecMul_transpose]; rfl⟩
  have onto (t) (ht : Function.Injective (r t)) : F ≤ (r t).range := by
    apply le_of_eq
    symm
    apply Submodule.eq_of_le_of_finrank_le (ran t)
    rw [LinearMap.finrank_range_of_inj ht]
    exact hlarge
  have sur := onto s (supported_inj a G hi s hs)
  have hp : T ≠ ⊥ := Submodule.one_le_finrank_iff.mp (hf.trans_le hlarge)
  obtain ⟨C,hC,hC0⟩ := T.ne_bot_iff.mp hp
  let c : T := ⟨C,hC⟩
  have nz : a.toCoefficients.gamma C ≠ 0 := fun h =>
    hC0 (a.gamma_injective (h.trans (map_zero _).symm))
  obtain ⟨i,gi⟩ := Function.ne_iff.mp nz
  have hiG : i ∈ G := by
    by_contra h
    exact gi ((Coefficients.mem_supportedTests _ _ _).mp hC i h)
  obtain ⟨v,hv⟩ := hs i
  let l := v ᵥ* a.V i
  have val (t : V K) : a.toCoefficients.beta (vecMulVec t v) i = l ⬝ᵥ t := by
    change a.rotate.toCoefficients.alpha (hyperplaneInput t v).val i = _
    rw [Coefficients.alpha_hyperplaneInput_apply,dotProduct_mulVec]
    rfl
  have hl : l ≠ 0 := fun h => hv (by rw [val,h,zero_dotProduct])
  obtain ⟨x,hx,hgood⟩ := choose_on_kernel a l
  have b0 : a.toCoefficients.beta (vecMulVec x v) i = 0 := (val x).trans hx
  have notinj : ¬Function.Injective (r x) := by
    intro inj
    obtain ⟨d,hd⟩ := onto x inj (ran s ⟨c,rfl⟩)
    have h := test_pair a G hi c d s x v hd.symm i hiG
    rw [b0,zero_mul] at h
    exact mul_ne_zero hv gi h
  have hker : (r x).ker ≠ ⊥ := fun h => notinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨d,hd,hd0⟩ := (r x).ker.ne_bot_iff.mp hker
  let A := {j | a.toCoefficients.gamma d.val j ≠ 0}
  have hrows : ∀ j ∈ A, a.V j ∈ matricesInto (S := Fin 4)
      (coordinateOrthogonal (coordinateHyperplane l)) := by
    intro j hj
    have hjG : j ∈ G := by
      by_contra h
      exact hj ((Coefficients.mem_supportedTests _ _ _).mp d.property j h)
    have hz : a.V j *ᵥ x = 0 := by
      funext q
      have e := test_pair a G hi d 0 x x (Pi.single q 1) (show d.val *ᵥ x = (0 : M4 K) *ᵥ x by
        rw [zero_mulVec]; exact hd) j hjG
      change a.toCoefficients.beta (vecMulVec x (Pi.single q 1)) j *
        a.toCoefficients.gamma d.val j = _ * a.toCoefficients.gamma (0 : M4 K) j at e
      rw [map_zero,Pi.zero_apply,mul_zero] at e
      have e' := (mul_eq_zero.mp e).resolve_right hj
      change a.rotate.toCoefficients.alpha (hyperplaneInput x (Pi.single q 1)).val j = 0 at e'
      rw [Coefficients.alpha_hyperplaneInput_apply,single_dotProduct,one_mul] at e'
      exact e'
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨u,rfl⟩ y hy
    change y ⬝ᵥ (u ᵥ* a.V j) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,show a.V j *ᵥ y = 0 from hgood j hz hy,dotProduct_zero]
  have hdim := hyper_dim l hl
  have hL : finrank K (coordinateOrthogonal (coordinateHyperplane l)) = 1 := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    omega
  have low := test_support_size a A d.val (by
    rw [Coefficients.mem_supportedTests]; exact fun _ h => not_ne_iff.mp h)
    (fun he => hd0 (Subtype.ext he))
  have high := row_count a hn hr A _ hL hrows
  omega

end
end Rank38
