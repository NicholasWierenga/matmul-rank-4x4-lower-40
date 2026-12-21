module

public import QuietClass
public import AxisStep
public import AnswerBound

@[expose] public section

/-! Every part of the lifted space supported on a single class
has dimension at most one. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {G : Set I}

theorem class_away (same : Class a η G) (i : I) (hi : i ∈ G)
    {N : Submodule K (I → K)} {x : I → K} (hx : x ∈ coordinateSection K N G)
    (u : V K) (zero : pts a η i ⬝ᵥ u = 0) : words a η u * x = 0 := by
  funext j
  rw [Pi.mul_apply,Pi.zero_apply]
  by_cases hj : j ∈ G
  · rw [same j hj i hi _ (words_mem _ _ u),words_apply,dotProduct_comm,zero,zero_mul]
  rw [(mem_coordinateSection.mp hx).2 _ hj,mul_zero]

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem class_cap (hr : Fintype.card I = 38) (same : Class a η G)
    (i : I) (hi : i ∈ G) :
    finrank K (coordinateSection K (lifted a η S v) G) ≤ 1 := by
  by_cases silent : lifted a η S v ≤ quiet a η
  · exact same.quiet_cap A.window.prep hr _ silent i hi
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
    (A.axis_cap silent P dp)
  change finrank K E ≤ 1
  omega

end Setting
end
end High39.Last
#print axioms High39.Last.Setting.class_cap
#print axioms High39.Last.Setting.obstruction
