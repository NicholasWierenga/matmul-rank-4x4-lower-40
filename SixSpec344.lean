module

public import RootPair344
public import EigenBasis344

@[expose] public section

/-! The four eigendirections, test and dual coordinates, and their
physical values at all arguments. -/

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

structure Spec (h : Chart a η) extends Split h.X where
  hr : Fintype.card I = 32
  nz : ∀ i, a.V i ≠ 0

theorem spectrum [IsAlgClosed K] [CharZero K] (h : Chart a η) (hr : Fintype.card I = 32)
    (nz : ∀ i, a.V i ≠ 0) : Nonempty (Spec h) := by
  obtain ⟨e⟩ := diagonalize h.cyc (fun _ ln _ ev => simple (h:=h) ⟨ln,ev⟩ hr nz)
  exact ⟨e,hr,nz⟩

namespace Spec
variable {h : Chart a η} (s : Spec h)

abbrev l (j : Fin 4) : Dual K (V K) := s.B.coord j

theorem root (j : Fin 4) : Root h (s.l j) (s.c j) := by
  constructor
  · intro e
    have t := DFunLike.congr_fun e (s.B j)
    simp [l] at t
  intro x
  have eq : (s.l j).comp h.X = s.c j • s.l j := by
    apply s.B.ext
    intro k
    simp only [LinearMap.comp_apply,s.eigen,map_smul,LinearMap.smul_apply,l,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_apply]
    by_cases hk : k = j
    · subst k; rfl
    simp [hk]
  exact DFunLike.congr_fun eq x

abbrev lam (j : Fin 4) : Dual K (Three K) := (s.l j).comp (h.action.flip (s.B j))
theorem lam_val (j : Fin 4) (u : Three K) : s.lam j u = s.l j (h.action u (s.B j)) := rfl

theorem lam_base (j : Fin 4) : s.lam j h.t.p = 1 := by
  rw [s.lam_val,h.lead,End.one_apply]
  simp [l]

theorem lam_mid (j : Fin 4) : s.lam j h.t.q = s.c j := by
  rw [s.lam_val,s.eigen,map_smul]
  simp [l]

variable [IsAlgClosed K] [CharZero K]

theorem lam_last (j : Fin 4) : s.lam j h.t.r = s.c j ^ 2 := by
  rw [s.lam_val,h.tail,sq,End.mul_apply,s.eigen,map_smul,s.eigen,smul_smul,map_smul]
  simp [l,sq]

theorem eigen_row (j : Fin 4) (u : Three K) :
    h.action u (s.B j) = s.lam j u • s.B j := by
  obtain ⟨x,y,z,rfl⟩ := h.t.span u
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    s.lam_base,s.lam_mid,s.lam_last,h.lead,h.tail,sq,End.mul_apply,End.one_apply,
    s.eigen,smul_eq_mul]
  module

theorem eigen_col (j : Fin 4) (u : Three K) (x : V K) :
    s.l j (h.action u x) = s.lam j u * s.l j x := by
  obtain ⟨r,t,v,rfl⟩ := h.t.span u
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    s.lam_base,s.lam_mid,s.lam_last,h.lead,h.tail,sq,End.mul_apply,End.one_apply,
    (s.root j).eigen,smul_eq_mul]
  ring

theorem at_slot (j : Fin 4) {i : I} (hi : i ∈ h.slots (s.c j)) (u : Three K) :
    rectWord a η u i = rectWord a η h.t.p i * s.lam j u := by
  have q := congrFun h.readX i
  rw [Pi.mul_apply,hi.2] at q
  have r : rectWord a η h.t.r i = rectWord a η h.t.p i * s.c j ^ 2 := by
    rw [← hi.2,← show h.labelY i = _ from hi.1,mul_comm]
    exact (div_mul_cancel₀ _ (h.live _)).symm
  obtain ⟨x,y,z,rfl⟩ := h.t.span u
  simp only [map_add,map_smul,s.lam_base,s.lam_mid,s.lam_last,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,q,r]
  ring

theorem equal_points (j : Fin 4) {i k : I} (hi : i ∈ h.slots (s.c j))
    (hk : k ∈ h.slots (s.c j)) : points a η i = points a η k := by
  apply word_equal _ _ h.frame.n
  obtain ⟨u,hu⟩ := a.exists_normalizing_row η h.frame.n.nonzero h.frame.n.one
  have e (b : I) (hb : b ∈ h.slots (s.c j)) :
      rectWord a η h.t.p b * s.lam j u = 1 := by
    rw [← s.at_slot _ hb u,rectWord_value]; exact hu b
  have eq := mul_right_cancel₀ (right_ne_zero_of_mul ((e i hi).trans_ne one_ne_zero))
    ((e i hi).trans (e k hk).symm)
  intro w hw
  rw [← rectWord_range a η h.frame.n.nonzero] at hw
  obtain ⟨v,rfl⟩ := hw
  rw [s.at_slot _ hi,s.at_slot _ hk,eq]

theorem populates (j : Fin 4) : ∃ i, i ∈ h.slots (s.c j) :=
  Set.nonempty_of_ncard_ne_zero (by rw [(pair (s.root j) s.hr s.nz).1];decide)

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.equal_points

