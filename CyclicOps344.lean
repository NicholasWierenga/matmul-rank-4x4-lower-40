module

public import BaseConic344

@[expose] public section

/-! A cyclic endomorphism controls the three evaluations and the
four test rows. -/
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

namespace Chart
variable (h : Chart a η)

abbrev t := h.g.t
abbrev X : End K (V K) := h.action h.t.q
abbrev b : V K := Yrect a η h.g.l h.t.p h.e

theorem lead : h.action h.t.p = 1 := by
  rw [show h.t.p = h.e from h.base.symm,h.one]

theorem tail [IsAlgClosed K] [CharZero K] : h.action h.t.r = h.X ^ 2 := by
  have conic : OnFirst a η h.t := h.g.conic h.frame.hd
  have he := h.transfer _ _ _ _ (family_conic h.frame.n conic)
  rw [h.lead,one_mul] at he
  exact he.trans (sq h.X).symm

theorem shift :
    Yrect a η h.g.l h.t.q = Yrect a η h.g.r h.t.p ∧
    Yrect a η h.g.l h.t.r = Yrect a η h.g.r h.t.q := by
  constructor
  · apply asWord_injective a
    rw [asWord_Yrect,asWord_Yrect]
    exact h.g.step
  apply asWord_injective a
  rw [asWord_Yrect,asWord_Yrect]
  exact h.g.next

theorem on_left (x : Three K) : Yrect a η h.g.l x h.e = h.action x h.b := by
  unfold b
  rw [h.on_family,h.base,Yrect_sym _ _ h.frame.n.nonzero h.g.l x]

theorem on_right (x : Three K) : Yrect a η h.g.r x h.e = h.action x (h.X h.b) := by
  unfold X
  rw [← h.on_left,h.shift.1,h.on_family,h.base,Yrect_sym _ _ h.frame.n.nonzero h.g.r x]

theorem cyclic [IsAlgClosed K] [CharZero K] (L : Submodule K (V K)) (hb : h.b ∈ L)
    (h1 : h.X h.b ∈ L) (h2 : h.X (h.X h.b) ∈ L) (h3 : h.X (h.X (h.X h.b)) ∈ L) :
    L = ⊤ := by
  have good (x : V K) (hx : x ∈ L) (hx1 : h.X x ∈ L) (hx2 : h.X (h.X x) ∈ L)
      (u : Three K) : h.action u x ∈ L := by
    obtain ⟨i,j,k,rfl⟩ := h.t.span u
    rw [map_add,map_add,map_smul,map_smul,map_smul,h.lead,h.tail,sq]
    exact L.add_mem (L.add_mem (L.smul_mem i hx) (L.smul_mem j hx1)) (L.smul_mem k hx2)
  apply h.all_family
  intro w y
  obtain ⟨i,j,rfl⟩ := h.g.span h.frame.hd w
  change tests a η y (i • h.g.l + j • h.g.r) h.e ∈ L
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  apply L.add_mem
  · apply L.smul_mem
    change Yrect a η h.g.l y h.e ∈ L
    rw [h.on_left]
    exact good _ hb h1 h2 y
  apply L.smul_mem
  change Yrect a η h.g.r y h.e ∈ L
  rw [h.on_right]
  exact good _ h1 h2 h3 y

theorem generate [IsAlgClosed K] [CharZero K] (L : Submodule K (V K))
    (stable : ∀ x ∈ L, h.X x ∈ L) (hb : h.b ∈ L) : L = ⊤ :=
  h.cyclic L hb (stable _ hb) (stable _ (stable _ hb)) (stable _ (stable _ (stable _ hb)))

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.cyclic
