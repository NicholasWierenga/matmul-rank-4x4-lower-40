module

public import SixAxes344
public import SixBlind344

@[expose] public section

/-! A projected residual is determined by any two entries. Off
the original conic, its four weights are all nonzero. -/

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

def Read (w : Fin 4 → K) : Prop := ∃ g ∈ h.J, ∀ j, s.view j g = w j

theorem read_zero {w : Fin 4 → K} (hw : s.Read w) {j k : Fin 4}
    (ne : j ≠ k) (hj : w j = 0) (hk : w k = 0) (l : Fin 4) : w l = 0 := by
  obtain ⟨g,hg,he⟩ := hw
  exact (he l).symm.trans (s.two_blind ne g hg ((he j).trans hj) ((he k).trans hk) _)

theorem read_cross {w v : Fin 4 → K} (hw : s.Read w) (hv : s.Read v) {j k : Fin 4}
    (ne : j ≠ k) (hj : w j = 0) (vj : v j = 0) (l : Fin 4) :
    v k * w l = w k * v l := by
  obtain ⟨g,hg,he⟩ := hw
  obtain ⟨b,hb,be⟩ := hv
  have rel (m : Fin 4) :
      s.view m (v k • g - w k • b) = v k * w m - w k * v m := by
    rw [map_sub,map_smul,map_smul,he,be,smul_eq_mul,smul_eq_mul]
  apply sub_eq_zero.mp
  rw [← rel]
  apply s.two_blind ne _ (h.J.sub_mem (h.J.smul_mem _ hg) (h.J.smul_mem _ hb))
  · rw [rel,hj,vj,mul_zero,mul_zero,sub_self]
  rw [rel,mul_comm,sub_self]

theorem weight_pair (i : I) (off : ¬ h.onConic i) {j k : Fin 4} (ne : j ≠ k)
    (hj : s.view j (restrictedRows a η i) = 0) (hk : s.view k (restrictedRows a η i) = 0) :
    False := by
  apply off
  apply split_conic h.missing _ (h.rows_live _ (s.nz i)) (h.labelX i) (h.labelY i)
  · apply s.recover ne _ (h.relX i)
    · rw [map_sub,s.view_shift,map_smul,hj,mul_zero,smul_zero,sub_self]
    rw [map_sub,s.view_shift,map_smul,hk,mul_zero,smul_zero,sub_self]
  apply s.recover ne _ (h.relY i)
  · rw [map_sub,s.view_shift,s.view_shift,map_smul,hj,mul_zero,mul_zero,smul_zero,sub_self]
  rw [map_sub,s.view_shift,s.view_shift,map_smul,hk,mul_zero,mul_zero,smul_zero,sub_self]

theorem read_weight (v : Axes K) (align : s.Aligned v)
    (i : I) (off : ¬ h.onConic i) :
    ∃ d : Fin 4 → K, (∀ j, d j ≠ 0) ∧
      ∀ x, rectWord a η (v x) i = 0 → s.Read (fun j => d j * side j x) := by
  choose c cn hc using align
  let d := fun j => s.view j (restrictedRows a η i) * c j
  have read (x : Three K) (hx : rectWord a η (v x) i = 0) :
      s.Read (fun j => d j * side j x) := by
    refine ⟨(h.action (v x)).comp (restrictedRows a η i),?_,?_⟩
    · apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      rw [h.coord_arg,hx,zero_mul]; rfl
    intro j
    change s.l j (h.action (v x) (restrictedRows a η i (s.f j))) = _
    rw [s.eigen_col,hc]
    change c j * side j x * s.view j (restrictedRows a η i) = d j * side j x
    unfold d
    ring
  refine ⟨d,?_,read⟩
  intro j hj
  have nz (k : Fin 4) (ne : j ≠ k) : d k ≠ 0 := by
    intro hk
    exact s.weight_pair i off ne ((mul_eq_zero.mp hj).resolve_right (cn _))
      ((mul_eq_zero.mp hk).resolve_right (cn _))
  obtain ⟨k,ne⟩ := exists_ne j
  let D := ((labelForm a η i).prod (s.lam k)).comp v.toLinearMap
  obtain ⟨x,hx,xn⟩ := D.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod,Three]))
  have h0 : rectWord a η (v x) i = 0 := by
    rw [← label_eval];exact congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have h1 : s.lam k (v x) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
  rw [hc] at h1
  have aux (l : Fin 4) (hl : j ≠ l) : side l x = 0 := by
    exact (mul_eq_zero.mp (s.read_zero (read x h0) ne.symm
      (show d j * side j x = 0 by rw [hj,zero_mul])
      (show d k * side k x = 0 by
        rw [(mul_eq_zero.mp h1).resolve_left (cn _),mul_zero]) l)).resolve_left (nz _ hl)
  apply xn
  have a0 : j ≠ 0 → x 0 = 0 := aux 0
  have a1 : j ≠ 1 → x 1 = 0 := aux 1
  have a2 : j ≠ 2 → x 2 = 0 := aux 2
  have a3 : j ≠ 3 → x 0 + x 1 + x 2 = 0 := aux 3
  fin_cases j <;> simp at a0 a1 a2 a3 <;> funext r <;> fin_cases r <;>
    simp_all

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.read_weight
