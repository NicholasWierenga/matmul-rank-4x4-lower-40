module

public import TracePlane344
public import SixAction344

@[expose] public section

/-! The endomorphisms attached to the three-space commute. The
argument avoids normal forms of pencils of binary quintics. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
local instance : AddCommGroup (Rank344.H a η) :=
  Submodule.addCommGroup (R:=K) (M:=Three K →ₗ[K] V K) _

namespace Model
variable (m : Model a η)

theorem commute [IsAlgClosed K] [CharZero K] (x y : Three K) :
    m.action x * m.action y = m.action y * m.action x := by
  by_contra ne
  obtain ⟨H,dh,low⟩ := Commuting.flat (K:=K) (W:=V K) (U:=Three K) (Y:=planeValues a η)
    m.Q m.action (by simp [Three]) (by simp [V]) m.small m.e m.good.1 m.one
    x y (m.observed x y) ne
  exact no_flat m.frame.n m.frame.hz H dh (fun u hu un => m.high u un (low u hu))

theorem act_swap [IsAlgClosed K] [CharZero K] (x y : Three K) (v : V K) :
    m.action x (m.action y v) = m.action y (m.action x v) :=
  DFunLike.congr_fun (m.commute x y) v

theorem on_family (w : D a η) (x y : Three K) :
    m.action x (Yrect a η w y m.e) = Yrect a η w y x :=
  m.act x _ (Yrect_mem _ _ m.frame.n.nonzero w y)

theorem all_family (P : Submodule K (V K))
    (sub : ∀ w y, Yrect a η w y m.e ∈ P) : P = ⊤ := by
  have le : Rank344.H a η ≤ P.comap (LinearMap.applyₗ m.e) := by
    rw [Yrect_span _ _ m.frame.n.nonzero]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,y⟩,rfl⟩
    exact sub w y
  apply top_unique
  intro x _
  obtain ⟨C,rfl⟩ := m.bij.2 x
  exact le C.property

theorem transfer [IsAlgClosed K] [CharZero K] (x y u v : Three K)
    (eq : ∀ w, Yrect a η w x y = Yrect a η w u v) :
    m.action x * m.action y = m.action u * m.action v := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  apply m.all_family
  intro w r
  rw [LinearMap.mem_ker,LinearMap.sub_apply,End.mul_apply,End.mul_apply,
    m.on_family,m.on_family,Yrect_sym _ _ m.frame.n.nonzero w r y,
    Yrect_sym _ _ m.frame.n.nonzero w r v]
  rw [← m.on_family w r y,← m.on_family w r v,m.act_swap x r,m.act_swap u r,
    m.on_family,m.on_family,Yrect_sym _ _ m.frame.n.nonzero w y x,
    Yrect_sym _ _ m.frame.n.nonzero w v u,eq,sub_self]

end Model
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Model.commute
#print axioms Rect33.Low.Six.Model.transfer
