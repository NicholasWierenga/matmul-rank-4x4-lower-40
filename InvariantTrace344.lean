module

public import ChartTrace344
public import OrbitStep344

@[expose] public section

/-! Restricting the six second matrices to an invariant plane is
an isomorphism. Its dual has no kernel on that plane. -/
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

variable [IsAlgClosed K] [CharZero K]

theorem cyc : Cyclic h.X h.b := ⟨by simp [V],h.generate⟩

theorem fits (L : Submodule K (V K)) (hl : Stable h.X L) (dim : finrank K L = 2) :
    ∃ u : Three K, u ≠ 0 ∧ (h.action u).range ≤ L := by
  let T := L.mkQ.comp (h.action.flip h.b)
  have small : finrank K (V K ⧸ L) < finrank K (Three K) := by
    rw [Submodule.finrank_quotient,dim]
    simp [V,Three]
  obtain ⟨u,hu,un⟩ := T.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt small)
  have big : L.comap (h.action u) = ⊤ := by
    apply h.generate
    · intro x hx
      change h.action u (h.action h.t.q x) ∈ L
      rw [h.act_swap]
      exact hl _ hx
    change h.action u h.b ∈ L
    exact (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp hu)
  refine ⟨u,un,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ L.comap (h.action u) by rw [big];exact Submodule.mem_top)

theorem prescribed (L : Submodule K (V K)) (hl : Stable h.X L) (dim : finrank K L = 2)
    (T : V K →ₗ[K] coordinateHyperplane η) :
    ∃ z : Z a η, ∀ x ∈ L, B a η z h.e x = T x := by
  let F := coordinateHyperplane η
  let E : Z a η →ₗ[K] L →ₗ[K] F :=
    { toFun z := (B a η z h.e).domRestrict L
      map_add' := by intros;rw [map_add,LinearMap.add_apply];rfl
      map_smul' := by intros;rw [map_smul,LinearMap.smul_apply];rfl }
  obtain ⟨u,un,inside⟩ := h.fits L hl dim
  have nz := a.secondConductorIntoFamily_nz η h.frame.n.nonzero h.frame.n.one h.frame.n.nz
  have inj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply Or.resolve_right _ un
    apply nz
    change B a η z u = 0
    rw [← h.at_arg]
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun hz ⟨_,inside ⟨x,rfl⟩⟩
  have df : finrank K F = 3 := by
    unfold F
    have ht := hyper_dim η h.frame.n.nonzero
    omega
  have eq : finrank K (Z a η) = finrank K (L →ₗ[K] F) := by
    rw [h.frame.hz,Module.finrank_linearMap,dim,df]
  obtain ⟨z,eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
    (T.domRestrict L)
  exact ⟨z,fun x hx => DFunLike.congr_fun eq ⟨x,hx⟩⟩

theorem avoid_plane (L : Submodule K (V K)) (hl : Stable h.X L) (dim : finrank K L = 2)
    (g : G η) (hg : g ∈ h.J) (into : g.range ≤ L) : g = 0 := by
  apply LinearMap.ext
  intro y
  by_contra yn
  obtain ⟨f,fn,_⟩ := Submodule.exists_le_ker_of_notMem
    (show g y ∉ (⊥ : Submodule K (V K)) from yn)
  obtain ⟨z,hz⟩ := h.prescribed L hl dim (f.smulRight y)
  have eq : (B a η z h.e).comp g = (f.comp g).smulRight y :=
    LinearMap.ext fun x => hz (g x) (into ⟨x,rfl⟩)
  have van : LinearMap.trace K (V K) (g.comp (B a η z h.e)) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hg) z
  rw [LinearMap.trace_comp_comm',eq,LinearMap.trace_smulRight] at van
  exact fn van

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.avoid_plane
