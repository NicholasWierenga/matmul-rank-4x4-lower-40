module

public import SixSpec344

@[expose] public section

/-! The two blind readings at different roots determine any residual
in the annihilator modulo the predecessor and its first shift. -/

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

def f (j : Fin 4) : coordinateHyperplane η :=
  Classical.choose (blind_nonempty (h:=h) (l:=s.l j) s.hr s.nz)

theorem f_mem (j : Fin 4) : s.f j ∈ h.blind (s.l j) :=
  (Classical.choose_spec (blind_nonempty (h:=h) (l:=s.l j) s.hr s.nz)).1

theorem f_nz (j : Fin 4) : (s.f j).val ≠ 0 :=
  (Classical.choose_spec (blind_nonempty (h:=h) (l:=s.l j) s.hr s.nz)).2

def view (j : Fin 4) : Dual K (G η) := (s.l j).comp (LinearMap.applyₗ (R:=K) (M₂:=V K) (s.f j))

theorem vanish_R (j : Fin 4) (g : G η) (hg : g ∈ h.R) : s.view j g = 0 :=
  (blind_iff _).mp (s.f_mem j) _ hg

theorem view_shift (j : Fin 4) (g : G η) : s.view j (h.KX g) = s.c j * s.view j g :=
  (s.root j).eigen _

theorem restore (j : Fin 4) (g : G η) (hg : s.view j g = 0) :
    ∃ v ∈ h.R, ∀ x, s.l j (v x) = s.l j (g x) := by
  have eq : h.blind (s.l j) = Submodule.span K {s.f j} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (s.f_mem j))
    rw [finrank_span_singleton (show s.f j ≠ 0 from fun e => s.f_nz j (congrArg Subtype.val e))]
    have d : finrank K (h.visible (s.l j)) + finrank K (h.blind (s.l j)) =
        finrank K (coordinateHyperplane η) :=
      Subspace.finrank_add_finrank_dualCoannihilator_eq (h.visible (s.l j))
    rw [projected_two (s.root j) s.hr s.nz] at d
    have := hyper_dim η h.frame.n.nonzero
    omega
  have mem : (s.l j).comp g ∈ h.visible (s.l j) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=h.visible (s.l j))]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp (eq.le hx)
    rw [map_smul,show ((s.l j).comp g) (s.f j) = 0 from hg,smul_zero]
  obtain ⟨v,hv,e⟩ := mem
  exact ⟨v,hv,DFunLike.congr_fun e⟩

theorem two_zero {j k : Fin 4} (ne : j ≠ k) (g : G η) (hg : g ∈ h.J)
    (hj : ∀ x, s.l j (g x) = 0) (hk : ∀ x, s.l k (g x) = 0) : g = 0 := by
  let T := (s.l j).prod (s.l k)
  have sur : Function.Surjective T := by
    rintro ⟨x,y⟩
    refine ⟨x • s.B j + y • s.B k,?_⟩
    simp [T,l,Basis.coord_apply,ne,Ne.symm ne]
  have dim := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,finrank_self,
    show finrank K (V K) = 4 by simp [V]] at dim
  apply narrow h.missing T.ker _ (by omega) _ hg
  · rintro _ ⟨x,rfl⟩
    exact Prod.ext (hj x) (hk x)
  intro x hx
  have a : s.l j x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have b : s.l k x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  exact Prod.ext (show s.l j (h.X x) = 0 by rw [(s.root j).eigen,a,mul_zero])
    (show s.l k (h.X x) = 0 by rw [(s.root k).eigen,b,mul_zero])

theorem recover {j k : Fin 4} (ne : j ≠ k) (g : G η) (hg : g ∈ h.J)
    (hj : s.view j g = 0) (hk : s.view k g = 0) :
    ∃ u ∈ h.R, ∃ v ∈ h.R, g = u + h.KX v := by
  obtain ⟨p,hp,ep⟩ := s.restore _ _ hj
  obtain ⟨q,hq,eq⟩ := s.restore _ _ hk
  let v := (s.c j - s.c k)⁻¹ • (p - q)
  let u := p - s.c j • v
  have hv : v ∈ h.R := h.R.smul_mem _ (h.R.sub_mem hp hq)
  have hu : u ∈ h.R := h.R.sub_mem hp (h.R.smul_mem _ hv)
  refine ⟨u,hu,v,hv,sub_eq_zero.mp ?_⟩
  apply s.two_zero ne _ (h.J.sub_mem hg (h.J.add_mem hu.1 hv.2))
  · intro x
    change s.l j (g x - (u x + h.X (v x))) = 0
    rw [map_sub,map_add,(s.root j).eigen,show u x = _ from
      (show u x = p x - s.c j • v x from rfl),map_sub,map_smul,smul_eq_mul,
      sub_add_cancel,ep,sub_self]
  intro x
  change s.l k (g x - (u x + h.X (v x))) = 0
  rw [map_sub,map_add,(s.root k).eigen,show u x = p x - s.c j • v x from rfl,
    map_sub,map_smul,smul_eq_mul,show v x = (s.c j - s.c k)⁻¹ • (p x - q x) from rfl,
    map_smul,smul_eq_mul,map_sub,eq]
  have hne := sub_ne_zero.mpr (s.inj.ne ne)
  field_simp
  ring

theorem two_blind {j k : Fin 4} (ne : j ≠ k) (g : G η) (hg : g ∈ h.J)
    (hj : s.view j g = 0) (hk : s.view k g = 0) (m : Fin 4) :
    s.view m g = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := s.recover ne g hg hj hk
  rw [map_add,s.view_shift,s.vanish_R _ _ hu,s.vanish_R _ _ hv,mul_zero,add_zero]

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.two_blind
