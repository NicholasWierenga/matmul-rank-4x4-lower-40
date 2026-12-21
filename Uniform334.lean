module

public import Residual334
public import Ratio334
public import TwoLines334

@[expose] public section

/-! The residual columns span all three dimensions. Their restrictions
to a generic plane cannot lie on two lines. Hence all their eigenvalues,
the cross-ratios of the four scalar coordinates, agree. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t) (η : P K)

def GoodPlane : Prop :=
  ∀ i j : I, ∃ g : P K, (a.V i *ᵥ f.y 0) ⬝ᵥ g = 0 ∧
    (a.V j *ᵥ f.y 0) ⬝ᵥ g = 0 ∧ η ⬝ᵥ g ≠ 0

theorem good_lift (hη : η ≠ 0) (h : GoodPlane a t f η)
    (i j : I) (hij : part a t f η i 0 ∈ Submodule.span K {part a t f η j 0})
    (g : P K) (hg : (a.V j *ᵥ f.y 0) ⬝ᵥ g = 0) : (a.V i *ᵥ f.y 0) ⬝ᵥ g = 0 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hij
  have hm : (a.V i *ᵥ f.y 0) - c • (a.V j *ᵥ f.y 0) ∈ Submodule.span K {η} := by
    rw [← orthogonal_span η hη]
    intro x hx
    change x ⬝ᵥ ((a.V i *ᵥ f.y 0) - c • (a.V j *ᵥ f.y 0)) = 0
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,sub_eq_zero]
    exact (DFunLike.congr_fun hc ⟨x,hx⟩).symm
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨y,hy,hz,yn⟩ := h i j
  have eq := congrArg (fun r : P K => r ⬝ᵥ y) hd
  simp only [sub_dotProduct,smul_dotProduct,hy,hz,mul_zero,sub_zero,smul_eq_mul] at eq
  have dz := (mul_eq_zero.mp eq).resolve_right yn
  rw [dz,zero_smul,eq_comm,sub_eq_zero] at hd
  rw [hd,smul_dotProduct,hg,smul_zero]

variable [IsAlgClosed K] (w : Window a η) (hz : finrank K (Z a η) = 4)
  (ht : Function.Injective (fun j => (t j).support)) (h : GoodPlane a t f η)
include w hz ht h

theorem uniform (i j : I) (hi : Residual a t i) (hj : Residual a t j) :
    topRatio (axis a t e η i) * botRatio (axis a t e η j) =
    topRatio (axis a t e η j) * botRatio (axis a t e η i) := by
  obtain ⟨T,hT⟩ := ratio_operator a t f e η w hz ht
  let A := axis a t e η
  let ev := fun r : I => topRatio (A r) / botRatio (A r)
  let v := fun r : I => part a t f η r 0
  have nz (r) (hr : Residual a t r) : botRatio (A r) ≠ 0 :=
    bot_ne _ (axis_inj a t f e η w hz ht r hr) rfl
  apply (div_eq_div_iff (nz i hi) (nz j hj)).mp
  by_contra ab
  let D := T.toLinearMap.dualMap
  have eigen (k) (hk : Residual a t k) : D (v k) = ev k • v k := by
    apply LinearMap.ext
    intro x
    change v k (T x) = (topRatio (A k) / botRatio (A k)) * v k x
    rw [div_mul_eq_mul_div,eq_div_iff (nz k hk),mul_comm]
    exact hT k x
  have d : finrank K (Module.Dual K (coordinateHyperplane η)) = 2 := by
    change finrank K (coordinateHyperplane η →ₗ[K] K) = 2
    rw [Module.finrank_linearMap,dimF η w.nonzero,finrank_self,mul_one]
  obtain ⟨g,gi,gj,gn⟩ := h i j
  have ng : g ≠ 0 := fun z => gn (by rw [z,dotProduct_zero])
  obtain ⟨k,hk,kn⟩ := residual_detect a t f 0 g ng
  apply kn
  rcases two_lines d D (v i) (v j) (v k) (ev i) (ev j) (ev k)
    (eigen i hi) (eigen j hj) (eigen k hk)
    (every_part a t f η w hz ht i hi 0) (every_part a t f η w hz ht j hj 0) ab with ci | cj
  · exact good_lift a t f η w.nonzero h k i ci g gi
  exact good_lift a t f η w.nonzero h k j cj g gj

end
end Rank334

#print axioms Rank334.uniform
