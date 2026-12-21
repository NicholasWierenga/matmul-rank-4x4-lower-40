module

public import Block344

@[expose] public section

/-! A two-dimensional space stable under coordinate multipliers
is supported on the union of any two zero sets separating two
independent coordinate evaluations. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


theorem two_slots (Y : Submodule K (I → K)) (d : finrank K Y = 2) :
    ∃ i j : I, (∃ z ∈ Y, z i = 0 ∧ z j ≠ 0) ∧
      ∀ y ∈ Y, y i = 0 → y j = 0 → y = 0 := by
  obtain ⟨x,hx,xn⟩ := Y.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K Y by omega))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp xn
  let f := coordinateEval Y i
  have fn : f ≠ 0 := fun e => hi (DFunLike.congr_fun e ⟨x,hx⟩)
  have e := Module.Dual.finrank_ker_add_one_of_ne_zero fn
  obtain ⟨z,hz,zn⟩ := f.ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K f.ker by omega))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show z.val ≠ 0 from fun e => zn (Subtype.ext e))
  have eq : Submodule.span K {z} = f.ker := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    rw [finrank_span_singleton zn]
    omega
  refine ⟨i,j,⟨z,z.property,hz,hj⟩,?_⟩
  intro y hy yi yj
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show (⟨y,hy⟩ : Y) ∈ f.ker from yi))
  have he : c • z.val = y := congrArg Subtype.val hc
  rw [← he,Pi.smul_apply,smul_eq_mul] at yj
  rw [← he,(mul_eq_zero.mp yj).resolve_right hj,zero_smul]

theorem two_zero_sets (Y : Submodule K (I → K)) (d : finrank K Y = 2)
    (word : I → I → K) (stable : ∀ i y, y ∈ Y → word i * y ∈ Y)
    (zero : ∀ i, word i i = 0) :
    ∃ i j : I, ∀ k, word i k ≠ 0 → word j k ≠ 0 → ∀ y ∈ Y, y k = 0 := by
  obtain ⟨i,j,⟨z,hz,zi,zj⟩,detect⟩ := two_slots Y d
  refine ⟨i,j,?_⟩
  intro k ni nj y hy
  have one := detect _ (stable j z hz)
    (by rw [Pi.mul_apply,zi,mul_zero]) (by rw [Pi.mul_apply,zero,zero_mul])
  have zk := (mul_eq_zero.mp (show word j k * z k = 0 from congrFun one k)).resolve_left nj
  let c := y j / z j
  have other := detect _ (stable i (y - c • z) (Y.sub_mem hy (Y.smul_mem _ hz)))
    (by rw [Pi.mul_apply,zero,zero_mul]) (by
      rw [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        show c * z j = y j from div_mul_cancel₀ _ zj,sub_self,mul_zero])
  have e : word i k * (y k - c * z k) = 0 := congrFun other k
  rw [zk,mul_zero,sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left ni

variable {a : Rect K I} {G : Set I}

theorem inactive_rows (L : Submodule K (V K)) (d : finrank K L = 1)
    (i : I) (h : ∀ B : Left (K:=K), a.toCoefficients.beta (includeRow L * B) i = 0) :
    a.V i ∈ matricesInto (S:=Fin 4) L := by
  have z : a.V i * includeRow L = 0 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro B
    rw [trace_mul_comm,Matrix.mul_assoc,Matrix.mul_zero,trace_zero]
    exact h B
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  apply (chart_id L d).2.ge
  rw [LinearMap.mem_ker,vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,z,vecMul_zero]

theorem kill_coordinate (B : Block a G) (i : G) :
    ∃ C ∈ a.toCoefficients.supportedTests G, C ≠ 0 ∧ a.toCoefficients.gamma C i.val = 0 := by
  let X := a.toCoefficients.supportedTests G
  let f : X →ₗ[K] K := ((LinearMap.proj i.val).comp a.toCoefficients.gamma).domRestrict X
  have small : finrank K K < finrank K X := by
    rw [finrank_self,show finrank K X = 2 from B.tests]
    decide
  obtain ⟨C,hC,cn⟩ := f.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt small)
  exact ⟨C,C.property,fun e => cn (Subtype.ext e),hC⟩

end
end Rect33.Low

#print axioms Rect33.Low.two_zero_sets
#print axioms Rect33.Low.inactive_rows

