module

public import SixSpec344

@[expose] public section

/-! The first matrices of a root pair have columns in its
root direction. A blind vector isolates the pair in a reconstruction. -/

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

theorem project (j : Fin 4) (u : Three K) (f x : V K) :
    (f ⬝ᵥ x) * s.lam j u =
      ∑ i, h.coeff (s.B j) i * rectWord a x u i * s.l j (f ᵥ* a.V i) := by
  have e := h.read (s.l j) f (vecMulVec x u) (s.B j)
  rw [vecMulVec_mul,h.test_row,s.eigen_row,vecMul_vecMulVec,map_smul,map_smul] at e
  simp only [l,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    at e
  exact e

theorem project_pair (j : Fin 4) (u : Three K) (i : I)
    (same : ∀ k ∈ h.slots (s.c j), a.U k = a.U i)
    (f : coordinateHyperplane η) (hf : f ∈ h.blind (s.l j)) (x : V K) :
    (f.val ⬝ᵥ x) * s.lam j u =
      rectWord a x u i * ∑ k, h.coeff (s.B j) k * s.l j (f.val ᵥ* a.V k) := by
  rw [s.project,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k ∈ liveSet a η
  · by_cases nz : s.l j (f.val ᵥ* a.V k) = 0
    · rw [nz,mul_zero,mul_zero,mul_zero]
    have e := same k (shoots (s.root j) _ hf (show k ∈ h.firing (s.l j) f from ⟨hi,nz⟩))
    rw [rectWord_value,rectWord_value,points,points,e]
    ring
  rw [h.outside _ hi,zero_mul,zero_mul,mul_zero]

theorem slot_zero (j : Fin 4) (i : I) (hi : i ∈ h.slots (s.c j))
    (x : V K) (u : Three K) (hu : s.lam j u = 0) :
    rectWord a x u i = 0 := by
  by_cases same : ∀ k ∈ h.slots (s.c j), a.U k = a.U i
  · obtain ⟨f,hf,fn⟩ := blind_nonempty (h:=h) (l:=s.l j) s.hr s.nz
    obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ fn
    have e := s.project_pair j h.t.p i same f hf y
    rw [dotProduct_comm,hy,s.lam_base,mul_one] at e
    have p := s.project_pair j u i same f hf x
    rw [hu,mul_zero] at p
    exact (mul_eq_zero.mp p.symm).resolve_right
      (right_ne_zero_of_mul (e.symm.trans_ne one_ne_zero))
  push Not at same
  obtain ⟨k,hk,ne⟩ := same
  have ep := s.equal_points j hk hi
  have t := (RectDirection.common_columns (a.U k) (a.U i) η (points a η i)
    (nonzero_points a η h.frame.n i) ep rfl ne (h.frame.dir k i (by
      intro r v
      rw [show a.U k *ᵥ η = a.U i *ᵥ η from ep,mul_comm]))).2
  have inL : points a x i ∈ Submodule.span K {points a η i} :=
    (mem_matricesInto _ _).mp t ⟨x,by rw [Matrix.vecMulLinear_apply,vecMul_transpose]⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp inL
  rw [rectWord_value,← hc,dotProduct_smul,← rectWord_value,s.at_slot _ hi,hu,mul_zero,smul_zero]

theorem slot_value (j : Fin 4) (i : I) (hi : i ∈ h.slots (s.c j))
    (x : V K) (u : Three K) :
    rectWord a x u i = rectWord a x h.t.p i * s.lam j u := by
  have e := s.slot_zero j i hi x (u - s.lam j u • h.t.p)
    (by rw [map_sub,map_smul,s.lam_base,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero,mul_comm] at e
  exact e

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.slot_value
