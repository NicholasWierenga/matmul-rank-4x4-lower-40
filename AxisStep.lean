module

public import OutputControl

@[expose] public section

/-! When the output on the lifted space is nonzero, the part that
answers only in a fixed row direction has dimension at most thirteen. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}


def along (a : Square K I) (η : V K) (S : Set (V K)) (v : V K)
    (P : Submodule K (V K)) : Submodule K (I → K) where
  carrier := {x | x ∈ lifted a η S v ∧ ∀ u : V K, (∀ f ∈ P, f ⬝ᵥ u = 0) → answer a η u x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => map_zero _⟩
  add_mem' := fun {_ _} x y => ⟨Submodule.add_mem _ x.1 y.1,fun u h => by
    rw [map_add,x.2 u h,y.2 u h,add_zero]⟩
  smul_mem' := fun c _ x => ⟨Submodule.smul_mem _ c x.1,fun u h => by
    rw [map_smul,x.2 u h,smul_zero]⟩

theorem along_base (prep : Prepared a η) (P : Submodule K (V K)) :
    B0 a η ≤ along a η S v P := fun _ hx =>
  ⟨base_in hx,fun u _ => quiet_iff.mp (base_quiet prep hx) u⟩

theorem off_axis (prep : Prepared a η) {P : Submodule K (V K)} (out : f ∉ P)
    {z : I → K} (hz : z ∈ fibre (globalDefect a η) f)
    (ax : words a η v * z ∈ along a η S v P) : words a η v * z ∈ quiet a η := by
  obtain ⟨w,wn,wh⟩ := separate_row P f out
  apply quiet_iff.mpr
  intro u
  let c := (f ⬝ᵥ u)/(f ⬝ᵥ w)
  have e : f ⬝ᵥ (u-c • w) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ wn,sub_self]
  have pw := kill prep hz v _ e
  change gammaOut a (words a η (u-c • w) * (words a η v * z)) = 0 at pw
  have zw : gammaOut a (words a η w * (words a η v * z)) = 0 := ax.2 w wh
  rw [map_sub,map_smul,sub_mul,smul_mul_assoc,map_sub,map_smul,zw,smul_zero,sub_zero] at pw
  exact pw

namespace Setting
variable [Infinite K] (A : Setting a η S v) (speaks : ¬lifted a η S v ≤ quiet a η)
include A speaks

theorem axis_step (P : Submodule K (V K)) (dp : finrank K P ≤ 3) :
    ∃ R : Submodule K (V K), finrank K R = finrank K P + 1 ∧
      along a η S v P < along a η S v R := by
  by_contra no
  apply speaks
  apply A.control_out P dp (quiet a η) (base_quiet A.window.prep)
  intro f hf out z hz
  let R := P ⊔ Submodule.span K {f}
  have sub : P ≤ R := le_sup_left
  have incl : along a η S v P ≤ along a η S v R := fun x hx =>
    ⟨hx.1,fun u hu => hx.2 u (fun g hg => hu _ (sub hg))⟩
  have back : along a η S v R ≤ along a η S v P :=
    by_contra (fun e => no ⟨R,Submodule.finrank_sup_span_singleton out,lt_of_le_not_ge incl e⟩)
  apply off_axis A.window.prep out hz (S:=S)
  have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
    (Submodule.subset_span (Set.mem_singleton f))
  exact back ⟨lift_in hf hz,fun u hu => kill A.window.prep hz v u (hu _ fr)⟩

theorem axis_cap (P : Submodule K (V K)) (dp : finrank K P = 1) :
    finrank K (along a η S v P) ≤ 13 := by
  obtain ⟨U,du,pu⟩ := A.axis_step speaks P (by omega)
  obtain ⟨R,dr,ur⟩ := A.axis_step speaks U (by omega)
  obtain ⟨T,dt,rt⟩ := A.axis_step speaks R (by omega)
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have l₂ := Submodule.finrank_lt_finrank_of_lt ur
  have l₃ := Submodule.finrank_lt_finrank_of_lt rt
  have sub : along a η S v T ≤ lifted a η S v := fun _ hx => hx.1
  have hi := (Submodule.finrank_mono sub).trans A.upper
  have cap := A.four
  omega

end Setting
end
end High39.Last
