module

public import OneJump

@[expose] public section

/-! A nonzero answer limits each one-direction subspace to
a single word whenever the defect values have dimension at most four. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last
variable {v : V K}

open High39.Last.Setting

namespace Jump
variable (A : Jump a η S n v)
include A
theorem control_out [Infinite K] (P : Submodule K (V K)) (dp : finrank K P ≤ 3)
    (D : Submodule K (I → K)) (base : B0 a η ≤ D)
    (all : ∀ f ∈ S, f ∉ P → ∀ z ∈ fibre (globalDefect a η) f, words a η v * z ∈ D) :
    lifted a η S v ≤ D := by
  obtain ⟨g,hg,out⟩ := Band.escape A.window.line A.window.live dp
  apply control D base
  intro f hf
  by_cases fp : f ∈ P
  · change fibre (globalDefect a η) f ≤ D.comap (LinearMap.mulLeft K (words a η v))
    apply A.band.specialize_many f hf g hg {0} (Set.finite_singleton _)
    intro t tn h
    have off : f+t • g ∉ P := fun e => out ((Submodule.smul_mem_iff P
      (show t ≠ 0 from tn)).mp ((Submodule.add_mem_iff_right P fp).mp e))
    exact all _ h off
  exact all _ hf fp



variable [Infinite K] (speaks : ¬ lifted a η S v ≤ quiet a η)
include speaks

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

theorem axis_cap (lo : 6 ≤ n) (P : Submodule K (V K)) (dp : finrank K P = 1) :
    finrank K (along a η S v P) ≤ 13 := by
  obtain ⟨U,du,pu⟩ := A.axis_step speaks P (by omega)
  obtain ⟨R,dr,ur⟩ := A.axis_step speaks U (by omega)
  obtain ⟨T,dt,rt⟩ := A.axis_step speaks R (by omega)
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have l₂ := Submodule.finrank_lt_finrank_of_lt ur
  have l₃ := Submodule.finrank_lt_finrank_of_lt rt
  have sub : along a η S v T ≤ lifted a η S v := fun _ hx => hx.1
  have hi := (Submodule.finrank_mono sub).trans A.upper
  have cap := A.four lo
  omega


variable {G : Set I}

theorem class_cap (lo : 6 ≤ n) (same : Class a η G)
    (i : I) (hi : i ∈ G) :
    finrank K (coordinateSection K (lifted a η S v) G) ≤ 1 := by
  let E := coordinateSection K (lifted a η S v) G
  let P := Submodule.span K {pts a η i}
  have pn : pts a η i ≠ 0 := by
    obtain ⟨r,ru⟩ := a.exists_normalizing_row η A.window.prep.hη A.window.prep.h1
    intro h
    have hu := ru i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at hu
    exact zero_ne_one hu
  have dp : finrank K P = 1 := finrank_span_singleton pn
  have sub : E ≤ along a η S v P := by
    intro x hx
    refine ⟨(mem_coordinateSection.mp hx).1,?_⟩
    intro u hu
    change gammaOut a (words a η u * x) = 0
    rw [class_away same i hi hx u (hu _ (Submodule.subset_span (Set.mem_singleton _))),map_zero]
  have eq : (E ⊓ B0 a η : Submodule K (I → K)) = ⊥ := by
    let H := coordinateHyperplane (pts a η i)
    have non : H ≠ ⊥ := by
      have d : finrank K H + 1 = 4 := hyper_dim _ pn
      intro h
      rw [h,finrank_bot] at d
      contradiction
    obtain ⟨u,hu,un⟩ := H.ne_bot_iff.mp non
    have wn : words a η u ≠ 0 :=
      fun h => un (words_injective _ _ A.window.prep.hη (h.trans (map_zero _).symm))
    apply eq_bot_iff.mpr
    intro x hx
    exact (A.window.prep.hnz _ (words_mem _ _ u) x hx.2
      (class_away same i hi hx.1 u hu)).resolve_left wn
  have low := Submodule.finrank_sup_add_finrank_inf_eq E (B0 a η)
  rw [eq,finrank_bot,b_dim _ _ A.window.prep.hη] at low
  have cap := (Submodule.finrank_mono (sup_le sub (along_base A.window.prep P))).trans
    (A.axis_cap speaks lo P dp)
  change finrank K E ≤ 1
  omega


end Jump
end
end Length39
