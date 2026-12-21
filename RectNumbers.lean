module

public import RectSupport
public import RectStrict

@[expose] public section

/-! With 31 labels the first conductor has dimension at most
three, and the second has dimension at least seven. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

open Rank344 RectKernel

structure Normal : Prop where
  nonzero : η ≠ 0
  regular : regularRect a η
  gen : MatrixColumnGeneric a.U η
  one : (1 : I → K) ∈ M a η
  nz : ∀ m ∈ M a η, ∀ y ∈ rectB a η, m*y = 0 → m = 0 ∨ y = 0

theorem sizeM (hη : η ≠ 0) : finrank K (M a η) = 3 := by
  have hF : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η hη
    omega
  rw [M,a.finrank_alphaOn,hF,Fintype.card_fin,Fintype.card_fin]

theorem product_support (G : Set I) (hg : ∀ i, i ∉ G → ∀ d ∈ D a η, d i = 0) :
    E a η ≤ (a.toCoefficients.supportedTests G).map a.toCoefficients.gamma := by
  intro x hx
  obtain ⟨C,rfl⟩ := mul_conductor_le (M a η) a.toCoefficients.gamma.range hx
  refine ⟨C,?_,rfl⟩
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  have sub : E a η ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro m _ d hd
    change m i * d i = 0
    rw [hg i hi _ hd,mul_zero]
  exact sub hx

variable (hr : Fintype.card I = 31) (n : Normal a η)
include hr n

theorem first_growth : D a η ≠ ⊥ → finrank K (D a η) < finrank K (E a η) := by
  intro hn
  have le : D a η ≤ E a η := le_mul_of_one_mem _ _ n.one
  by_contra! he
  have eq := Submodule.eq_of_le_of_finrank_le le he
  exact hn (no_invariant a η hr n.nonzero n.one n.gen _ le eq.ge)

theorem loss_at_plane [Infinite K] (hd : 1 ≤ finrank K (D a η)) (x : I → K) (hx : x ∈ M a η)
    (hn : x ≠ 0) (hall : ∀ d ∈ D a η, x*d = 0) : finrank K (E a η) ≤ 4 := by
  let G := {i | active (D a η) i}
  obtain ⟨w,hw,hw0,live⟩ := live_element (D a η) G hd (fun _ hi => hi)
  let d : D a η := ⟨w,hw⟩
  obtain ⟨F,hf,cols,_⟩ := a.conductor_support_stationary_columns η n.nonzero n.gen d
  have hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F :=
    fun i hi => cols i (live i hi)
  change finrank K F = finrank K ((M a η).map (LinearMap.mulRight K w)) at hf
  have fpos : 1 ≤ finrank K F := by
    rw [hf]
    exact Submodule.one_le_finrank_iff.mpr (Submodule.ne_bot_iff _ |>.mpr
      ⟨w,⟨1,n.one,one_mul _⟩,hw0⟩)
  have fcap : finrank K F ≤ 2 := by
    let T := (LinearMap.mulRight K w).domRestrict (M a η)
    have hk : T.ker ≠ ⊥ := T.ker.ne_bot_iff.mpr
      ⟨⟨x,hx⟩,hall w hw,fun h => hn (congrArg Subtype.val h)⟩
    have ht := T.finrank_range_add_finrank_ker
    rw [sizeM _ _ n.nonzero] at ht
    have cap := Submodule.one_le_finrank_iff.mpr hk
    rw [hf,← LinearMap.range_domRestrict]
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left cap _).trans ht.le)
  have sub := product_support a η G (fun i hi _ h => by_contra (fun he => hi ⟨_,h,he⟩))
  apply (Submodule.finrank_mono sub).trans
  apply (Submodule.finrank_map_le _ _).trans
  by_cases e : finrank K F = 2
  · exact plane_tests a η hr n.nonzero n.one F G hG e
  have one : finrank K F = 1 := by omega
  rw [(one_label a η hr n.nonzero n.one F G hG one).1,finrank_bot]
  decide

theorem first_three [IsAlgClosed K] : finrank K (D a η) ≤ 3 := by
  by_contra! big
  have dpos : 1 ≤ finrank K (D a η) := by omega
  have dn := Submodule.one_le_finrank_iff.mp dpos
  have g := first_growth a η hr n dn
  have large := rect_strict a η n.nonzero n.regular n.nz
  obtain ⟨x,hx,xn,hh⟩ := common_zero (M a η) (D a η) (E a η)
    (sizeM _ _ n.nonzero) n.one (le_mul_of_one_mem _ _ n.one) rfl (by omega)
    (no_invariant a η hr n.nonzero n.one n.gen) dn
  have small := loss_at_plane a η hr n dpos x hx xn hh
  omega

theorem conductor_sizes [IsAlgClosed K] :
    7 ≤ finrank K (Z a η) ∧ finrank K (Z a η) ≤ 10 ∧
    10 ≤ finrank K (D a η) + finrank K (Z a η) := by
  have hf := hyper_dim η n.nonzero
  have hf' : finrank K (coordinateHyperplane η) = Fintype.card (Fin 4) - 1 := by
    rw [Fintype.card_fin];omega
  have dz := a.restricted_two_conductor_dimension_sum_bound (coordinateHyperplane η)
    1 (by decide) hf' n.one (by decide)
  simp only [Fintype.card_fin,hr] at dz
  change 48 ≤ finrank K (D a η) + finrank K (Z a η) + 38 at dz
  have h := first_three a η hr n
  have low : 7 ≤ finrank K (Z a η) := by omega
  have gro := saturated_growth_of_noZeroDivisors _ _ n.one
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (Z a η))) n.nz
  have le := Submodule.finrank_mono (mul_conductor_le (M a η) (rectB a η))
  rw [rectB_size a η n.nonzero] at le
  rw [sizeM a η n.nonzero] at gro
  unfold rectB at le
  exact ⟨low,by unfold Z at *;omega,by omega⟩

end
end Rank39
