module

public import SixShift344

@[expose] public section

/-! For a nonroot active label, the pencil of symmetric families
vanishing at that label has exactly one projective choice. -/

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

theorem relation (r : Fin 4 → K) (rel : ∀ u, ∑ j, s.lam j u * r j = 0)
    (k : Fin 4) (zero : r k = 0) : ∀ j, r j = 0 := by
  obtain ⟨v,hv⟩ := s.axes
  choose c cn hc using hv
  have e (x : Three K) :
      c 0 * x 0 * r 0 + c 1 * x 1 * r 1 + c 2 * x 2 * r 2 +
        c 3 * (x 0 + x 1 + x 2) * r 3 = 0 := by
    have h := rel (v x)
    simp only [Fin.sum_univ_four,hc] at h
    exact h
  have a : c 0 * r 0 + c 3 * r 3 = 0 := by simpa [xyz] using e (xyz 1 0 0)
  have b : c 1 * r 1 + c 3 * r 3 = 0 := by simpa [xyz] using e (xyz 0 1 0)
  have d : c 2 * r 2 + c 3 * r 3 = 0 := by simpa [xyz] using e (xyz 0 0 1)
  have last : c 3 * r 3 = 0 := by
    fin_cases k
    · rw [show r 0 = 0 from zero,mul_zero,zero_add] at a; exact a
    · rw [show r 1 = 0 from zero,mul_zero,zero_add] at b; exact b
    · rw [show r 2 = 0 from zero,mul_zero,zero_add] at d; exact d
    rw [show r 3 = 0 from zero,mul_zero]
  rw [last,add_zero] at a b d
  intro j
  fin_cases j
  · exact (mul_eq_zero.mp a).resolve_left (cn _)
  · exact (mul_eq_zero.mp b).resolve_left (cn _)
  · exact (mul_eq_zero.mp d).resolve_left (cn _)
  exact (mul_eq_zero.mp last).resolve_left (cn _)

def wt (i : I) (z : V K) (j : Fin 4) : K := s.l j z * h.coeff (s.B j) i

omit [IsAlgClosed K] [CharZero K] in
theorem expand (i : I) (z : V K) (u : Three K)
    (eigen : ∀ j, h.action u (s.B j) = s.lam j u • s.B j) :
    h.coeff (h.action u z) i = ∑ j, s.lam j u * s.wt i z j := by
  conv => lhs;rw [← s.B.sum_repr z]
  rw [map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,eigen,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  unfold wt l
  rw [Basis.coord_apply]
  ring

theorem unique (i : I) (hi : i ∈ liveSet a η) (plain : s.Plain (h.labelX i))
    (z : V K) (zero : ∀ u, h.coeff (h.action u z) i = 0) :
    ∃ d : K, z = d • h.cut (h.labelX i) := by
  let w := h.cut (h.labelX i)
  have rel (u) : ∑ j, s.lam j u * s.wt i w j = 0 := by
    rw [← s.expand i w u (fun j => s.eigen_row j u),show w = h.cut (h.labelX i) from rfl,
      h.family_cut,Pi.mul_apply,h.word_val,sub_self,zero_mul,mul_zero]
  have full (k) : h.coeff (s.B k) i ≠ 0 := by
    intro van
    have e := s.relation _ rel k (by rw [wt,van,mul_zero])
    have empty (j) : h.coeff (s.B j) i = 0 :=
      (mul_eq_zero.mp (e j)).resolve_left (s.cut_full plain j)
    obtain ⟨v,hv⟩ := h.inside i hi
    apply hv
    rw [← s.B.sum_repr v,map_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _ => by rw [map_smul,Pi.smul_apply,empty j,smul_zero])
  let d := s.l 0 z / s.l 0 w
  have dep (u) : ∑ j, s.lam j u * s.wt i (z - d • w) j = 0 := by
    rw [← s.expand i _ u (fun j => s.eigen_row j u),map_sub,map_smul,map_sub,map_smul,
      Pi.sub_apply,Pi.smul_apply,zero,s.expand i w u (fun j => s.eigen_row j u),rel,smul_zero,sub_self]
  have at0 : s.wt i (z - d • w) 0 = 0 := by
    rw [wt,map_sub,map_smul,smul_eq_mul,show d = s.l 0 z / s.l 0 w from rfl,
      div_mul_cancel₀ _ (show s.l 0 w ≠ 0 from s.cut_full plain _),sub_self,zero_mul]
  have e := s.relation _ dep 0 at0
  refine ⟨d,sub_eq_zero.mp ?_⟩
  apply s.B.ext_elem_iff.mpr
  intro j
  rw [map_zero]
  exact (mul_eq_zero.mp (e j)).resolve_right (full j)

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.unique

