module

public import SixDiagonal344
public import SixSlots344

@[expose] public section

/-! A blind vector recovers each first reading transverse to its
root, using only the labels outside the conic. This conflicts
with simultaneous preservation of the three diagonal directions. -/

namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart

namespace Spec

variable [IsAlgClosed K] [CharZero K]
variable {h : Chart a η} (s : Spec h)

theorem forced (j : Fin 4) (u : Three K) (un : u ≠ 0) (miss : s.lam j u = 0)
    (x : V K) (off : ∀ i, ¬h.onConic i → rectWord a x u i = 0) :
    (s.f j).val ⬝ᵥ x = 0 := by
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ un
  let C := vecMulVec p (s.B j)
  have e : s.l j ((s.f j).val ᵥ* (vecMulVec x u * C)) =
      ∑ i, (a.toCoefficients.gamma C i * rectWord a x u i) *
        s.l j ((s.f j).val ᵥ* a.V i) := by
    rw [a.rotate.rotate.exact_formula]
    change s.l j ((s.f j).val ᵥ* (∑ i,
      (a.toCoefficients.gamma C i * rectWord a x u i) • a.V i)) = _
    rw [Matrix.vecMul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [vecMul_smul,map_smul,smul_eq_mul]
  have z : u ᵥ* C = s.B j := by
    rw [show C = vecMulVec p (s.B j) from rfl,vecMul_vecMulVec,dotProduct_comm,hp,one_smul]
  rw [vecMulVec_mul,z,vecMul_vecMulVec,map_smul,smul_eq_mul,
    show s.l j (s.B j) = 1 by simp [l],mul_one] at e
  rw [e]
  apply Finset.sum_eq_zero
  intro i _
  by_cases on : h.onConic i
  · by_cases eq : h.labelX i = s.c j
    · rw [s.slot_zero j i ⟨on,eq⟩ _ _ miss,mul_zero,zero_mul]
    rw [away (s.root j) _ (s.f_mem j) i on eq,mul_zero]
  rw [off i on,mul_zero,zero_mul]

theorem no_axes {c : I → Kˣ} {h : Chart (a.rescale c) η} (s : Spec h)
    {v : Axes K} (align : s.Aligned v)
    (P : V K →ₗ[K] Three K) (sur : Function.Surjective P)
    (keep : ∀ i, ¬h.onConic i → AxisPreserving P (coeffMap a v i)) : False := by
  let f := dotProductBilin K K (s.f 0).val
  have exploit (x : V K) (b d : K) (nz : b ≠ 0 ∨ d ≠ 0)
      (kill : ∀ i, ¬h.onConic i → b * coeffMap a v i x 1 + d * coeffMap a v i x 2 = 0) :
      f x = 0 := by
    apply s.forced 0 (v (xyz 0 b d)) _ _ x
    · intro i hi
      rw [scaled_word,coeff_word,zero_mul,zero_add,kill i hi,mul_zero]
    · rw [ne_eq,map_eq_zero_iff v v.injective]
      intro e
      exact nz.elim (fun nb => nb (congrFun e 1)) (fun nd => nd (congrFun e 2))
    obtain ⟨t,_,ht⟩ := align 0
    rw [ht,show side 0 (xyz 0 b d) = 0 from rfl,mul_zero]
  have first (x : V K) (hx : P x 0 = 0) (eq : P x 2 = P x 1) : f x = 0 := by
    apply exploit x 1 (-1) (Or.inl one_ne_zero)
    intro i hi
    rw [((keep i hi).1 _ hx eq).2,one_mul,neg_one_mul,add_neg_cancel]
  have second (x : V K) (hx : P x 1 = 0) (eq : P x 2 = P x 0) : f x = 0 := by
    apply exploit x 1 0 (Or.inl one_ne_zero)
    intro i hi
    rw [((keep i hi).2.1 _ hx eq).1,mul_zero,zero_mul,zero_add]
  have third (x : V K) (hx : P x 2 = 0) (eq : P x 0 = P x 1) : f x = 0 := by
    apply exploit x 0 1 (Or.inr one_ne_zero)
    intro i hi
    rw [((keep i hi).2.2 _ hx eq).1,mul_zero,zero_mul,zero_add]
  obtain ⟨u,hu⟩ := sur (xyz 0 1 1)
  obtain ⟨w,hw⟩ := sur (xyz 1 0 1)
  have fu := first u (by rw [hu];rfl) (by rw [hu];rfl)
  have fw := second w (by rw [hw];rfl) (by rw [hw];rfl)
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (s.f_nz 0)
  have fx : f x = 1 := by rw [dotProduct_comm] at hx;exact hx
  let b := (P x 1 - P x 0 + P x 2) / 2
  let d := (P x 0 - P x 1 + P x 2) / 2
  have z := third (x - b • u - d • w)
    (by simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hu,hw,
        show xyz (0 : K) 1 1 2 = 1 from rfl,show xyz (1 : K) 0 1 2 = 1 from rfl,b,d];ring)
    (by simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hu,hw,
        xyz,Matrix.cons_val_zero,Matrix.cons_val_one,b,d];ring)
  rw [map_sub,map_sub,map_smul,map_smul,fu,fw,fx,smul_zero,smul_zero,sub_zero,sub_zero] at z
  exact one_ne_zero z

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.no_axes
