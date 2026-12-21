module

public import NoFive344
public import ExtremalSecond

@[expose] public section

/-! Killing all labels at a fixed missing direction still leaves
four dimensions of the second conductor. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

def on_set (G : Set I) : (I → K) →ₗ[K] G → K := LinearMap.pi fun i => LinearMap.proj i.val

abbrev hidden (a : Rect K I) (η : V K) (G : Set I) :=
  ((on_set (K:=K) G).domRestrict (Z a η)).ker

variable {G : Set I} {b : V K}

theorem hidden_zero (hb : b ∈ a.toCoefficients.supportedTestImage G)
    (w : Z a η) (hw : w ∈ hidden a η G) (v : Three K) :
    response a η v b w = 0 := by
  have kill : a.toCoefficients.supportedTestImage G ≤ (realize a η w v).vecMulLinear.ker := by
    apply iSup_le
    intro C
    have zero : C.val * realize a η w v = 0 := by
      rw [a.rotate.exact_formula]
      apply Finset.sum_eq_zero
      intro i _
      change (a.toCoefficients.beta (realize a η w v) i *
        a.toCoefficients.gamma C.val i) • a.U i = 0
      by_cases hi : i ∈ G
      · have hz : w.val i = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨i,hi⟩
        rw [beta_realize,Pi.mul_apply,hz,mul_zero,zero_mul,zero_smul]
      rw [(Coefficients.mem_supportedTests _ _ _).mp C.property i hi,mul_zero,zero_smul]
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,
      zero,vecMul_zero]
  exact kill hb

abbrev multiply (a : Rect K I) (η : V K) (u : Three K) :=
  (LinearMap.mulLeft K (rectWord a η u)).domRestrict (Z a η)

theorem multiply_inj (n : Normal a η) (u : Three K) (un : u ≠ 0) :
    Function.Injective (multiply a η u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w ew
  have mn : rectWord a η u ≠ 0 := fun e =>
    un (rectWord_inj a η n.nonzero (e.trans (map_zero _).symm))
  have mem := conductor_le_of_one_mem (rectB a η) _ n.one w.property
  exact Subtype.ext ((n.nz _ ⟨_,(hyperplaneInput η u).property,rfl⟩ _ mem ew).resolve_left mn)

theorem hidden_size (n : Normal a η) (z : 8 ≤ finrank K (Z a η))
    (u : Three K) (un : u ≠ 0) (zero : ∀ i ∈ G, rectWord a η u i = 0) :
    4 ≤ finrank K (hidden a η G) := by
  let f := on_set (K:=K) G
  have into (w : Z a η) : multiply a η u w ∈ rectB a η :=
    mem_conductor.mp w.property _ ⟨_,(hyperplaneInput η u).property,rfl⟩
  let A := (multiply a η u).codRestrict (rectB a η) into
  have ai : Function.Injective A :=
    fun _ _ h => multiply_inj n u un (congrArg Subtype.val h)
  have le : A.range ≤ (f.domRestrict (rectB a η)).ker := by
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change rectWord a η u i.val * w.val i.val = 0
    rw [zero i.val i.property,zero_mul]
  have size := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj ai] at size
  have lhs := (f.domRestrict (rectB a η)).finrank_range_add_finrank_ker
  rw [rectB_size a η n.nonzero] at lhs
  have rhs := (f.domRestrict (Z a η)).finrank_range_add_finrank_ker
  have sub : (f.domRestrict (Z a η)).range ≤ (f.domRestrict (rectB a η)).range := by
    rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict]
    exact Submodule.map_mono (conductor_le_of_one_mem (rectB a η) _ n.one)
  have low := Submodule.finrank_mono sub
  change 4 ≤ finrank K (f.domRestrict (Z a η)).ker
  omega

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.hidden_size
#print axioms Rect33.Eighteen.hidden_zero

