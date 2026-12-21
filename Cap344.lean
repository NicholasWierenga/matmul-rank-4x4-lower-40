module

public import Simple344
public import Slice344
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section

/-! A three-dimensional supported section in a column plane
requires at least twelve labels. Pick a generic column in the
plane before choosing the supported rank-one test. Its support
already spans all eight first coefficients. -/
namespace Rect33
open MMRank Matrix Module Rank39 Rank344 Projection44
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem erase_one (a : Rect K I) (G : Set I) (i : I) :
    finrank K (a.toCoefficients.supportedTests G) ≤
      finrank K (a.toCoefficients.supportedTests (G \ {i})) + 1 := by
  let X := a.toCoefficients.supportedTests G
  let f : X →ₗ[K] K := ((LinearMap.proj i).comp a.toCoefficients.gamma).domRestrict X
  have sub : f.ker.map X.subtype ≤ a.toCoefficients.supportedTests (G \ {i}) := by
    rintro _ ⟨C,hC,rfl⟩
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro j hj
    by_cases e : j = i
    · subst j
      exact hC
    exact (Coefficients.mem_supportedTests _ _ _).mp C.property j
      (fun h => hj ⟨h,e⟩)
  have d := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at d
  have e := f.range.finrank_le
  rw [finrank_self] at e
  rw [← f.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add d e

variable [Infinite K] (a : Rect K I) (H : Submodule K (Three K)) (dh : finrank K H = 2)
include dh

theorem wide_column : ∃ p ∈ H, p ≠ 0 ∧
    ∀ J : Set I, p ∈ matrixColumnCore (Submodule.span K (a.U '' J)) →
      8 ≤ finrank K (Submodule.span K (a.U '' J)) := by
  let Bad := {J : Set I // finrank K (Submodule.span K (a.U '' J)) < 8}
  let F (j : Bad) := (matrixColumnCore (Submodule.span K (a.U '' j.val))).comap H.subtype
  have proper (j : Bad) : F j ≠ ⊤ := by
    intro top
    have sub : H ≤ matrixColumnCore (Submodule.span K (a.U '' j.val)) := by
      intro p hp
      exact (show (⟨p,hp⟩ : H) ∈ F j by rw [top];exact Submodule.mem_top)
    have hi := Submodule.finrank_mono (matricesColumns_le_of_le_core _ H sub)
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin,dh] at hi
    exact Nat.not_le_of_lt j.property hi
  obtain ⟨p,hp⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F proper
  refine ⟨p.val,p.property,?_,?_⟩
  · intro z
    let j : Bad := ⟨∅,by
      rw [Set.image_empty,Submodule.span_empty,finrank_bot];decide⟩
    exact hp j (show p ∈ F j from (Subtype.ext z : p = 0).symm ▸ (F j).zero_mem)
  intro J h
  exact le_of_not_gt (fun e => hp ⟨J,e⟩ h)

theorem twelve (G : Set I) (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) H)
    (d : 3 ≤ finrank K (a.toCoefficients.supportedTests G))
    (e : finrank K (a.toCoefficients.supportedTestImage G) ≤ 2) :
    12 ≤ G.ncard := by
  obtain ⟨p,hp,pn,wide⟩ := wide_column a H dh
  obtain ⟨b,bn,hc⟩ := simple_on a H G hG dh d e p hp pn
  let J := support a (vecMulVec p b)
  have sub := a.fixedColumnSpace_le_span_of_gamma_supported J p b bn
    (fun i hi => not_not.mp hi)
  have du := wide J (fun x => sub ⟨x,rfl⟩)
  have cap := a.supportedTests_capacity H G hG
  rw [dh] at cap
  have dv := a.supportedTestImage_mass G
  rw [Fintype.card_fin] at dv
  have hi := slice_inequality a G p b pn bn hc
  rw [Fintype.card_fin] at hi
  unfold J at du
  omega

theorem plane_cap (hr : Fintype.card I = 32) (η : V K) (n : Normal a η)
    (G : Set I) (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) H) :
    finrank K (a.toCoefficients.supportedTests G) ≤ 2 ∧ G.ncard ≤ 10 := by
  have bound := plane_test_bound a hr η n H G hG dh
  suffices lo : finrank K (a.toCoefficients.supportedTests G) ≤ 2 from ⟨lo,by omega⟩
  by_contra! bad
  have dg := twelve a H dh G hG bad bound.1
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.ncard ≠ 0)
  let T := G \ {i}
  have sub : ∀ j ∈ T, (a.U j).transpose ∈ matricesInto (S := Fin 4) H :=
    fun j hj => hG j hj.1
  have ab := erase_one a G i
  have e := (plane_test_bound a hr η n H T sub dh).1
  have big : 3 ≤ finrank K (a.toCoefficients.supportedTests T) := by unfold T;omega
  have hi' := twelve a H dh T sub big e
  unfold T at hi'
  rw [Set.ncard_sdiff_singleton_of_mem hi] at hi'
  omega

end
end Rect33

#print axioms Rect33.twelve
#print axioms Rect33.plane_cap
