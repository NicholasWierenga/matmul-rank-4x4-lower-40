module

public import OrbitConic344
public import ChartRelations344
public import InvariantTrace344

@[expose] public section

/-! A predecessor of dimension three would put every first label
on the same conic. -/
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
variable (h : Chart a η)

theorem coord_onto : h.coord.range = ⊤ := by
  have bot : h.coord.range.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_dualCoannihilator] at hz
    apply Subtype.ext
    funext i
    have e := hz (h.coord (restrictedRows a η i)) ⟨_,rfl⟩
    rw [h.first_read] at e
    exact (mul_eq_zero.mp e).resolve_left (h.live i)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=h.coord.range),bot,
    Submodule.dualAnnihilator_bot]

theorem Jdim : finrank K h.J = 6 := by
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η h.frame.n.nonzero
    omega
  have d := h.coord.finrank_range_add_finrank_ker
  rw [h.coord_onto,finrank_top,Subspace.dual_finrank_eq,h.frame.hz,
    show finrank K (G η) = 12 by unfold G;rw [Module.finrank_linearMap,hf];simp [V]] at d
  unfold J
  omega

include h in
theorem rows_live (i : I) (nz : a.V i ≠ 0) : restrictedRows a η i ≠ 0 := by
  intro z
  have r := lift_one h.frame.n i (by rw [z,LinearMap.range_zero,finrank_bot];omega)
  have out : η ∉ (a.V i).mulVecLin.range := by
    intro e
    change finrank K (a.V i).mulVecLin.range ≤ 1 at r
    rw [LinearMap.finrank_range_of_inj (h.frame.n.regular i e),
      show finrank K (V K) = 4 by simp [V]] at r
    omega
  have zero (x : V K) : a.V i *ᵥ x = 0 := by
    have mem : a.V i *ᵥ x ∈ Submodule.span K {η} := by
      apply pair_span
      intro g
      rw [dotProduct_mulVec,show g.val ᵥ* a.V i = 0 from DFunLike.congr_fun z g,zero_dotProduct]
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    by_cases cn : c = 0
    · rw [← hc,cn,zero_smul]
    exact (out (((a.V i).mulVecLin.range.smul_mem_iff cn).mp ⟨x,hc.symm⟩)).elim
  apply nz
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.ext zero

variable [IsAlgClosed K] [CharZero K]

theorem missing : Missing h.X h.b h.J := ⟨h.cyc,h.avoid_plane⟩

theorem Rdim : finrank K h.R ≤ 3 := by
  have le := pre_bound h.missing
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η h.frame.n.nonzero
    omega
  exact le.trans_eq hf

theorem global_conic (three : finrank K h.R = 3) (nz : ∀ i, a.V i ≠ 0) :
    ∀ i, h.onConic i := by
  have split := all_split h.missing h.Jdim.le three
  intro i
  exact split_conic h.missing _ (h.rows_live i (nz i)) (h.labelX i) (h.labelY i)
    (split _ (h.relX i)) (split _ (h.relY i))

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.Rdim
#print axioms Rect33.Low.Six.Chart.global_conic
