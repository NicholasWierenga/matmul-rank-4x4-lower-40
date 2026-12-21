module

public import IncidentDefect40

@[expose] public section

/-! At a projected rank-two evaluation shared by a fixed system, the full answer of every lift vanishes. No degree classification of defect lines is needed. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Last.Setting

theorem killed_lift [Infinite K] (A : Jump a η S 4 v)
    {D : Submodule K (Maps K)} (fixed : Settled a η S D)
    (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0)
    (drop : 2 ≤ finrank K (rowQ a η f w).ker)
    (z : I → K) (hz : z ∈ fibre (globalDefect a η) f) :
    words a η v * z ∈ quiet a η := by
  let T := atRow S w.val
  have ft : f ∈ T := ⟨hf,(dotProduct_comm w.val f).trans w.property⟩
  let x := words a η v * z
  let Q := (B0 a η).mkQ
  have mem : Q x ∈ defects a η T v := ⟨z,fibre_in _ _ ft hz,rfl⟩
  have common (y : I → K) (e : Q y = Q x) (s : V K) (sn : f ⬝ᵥ s ≠ 0)
      (zero : answer a η s y = 0) : x ∈ quiet a η := by
    have small : y-x ∈ B0 a η :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change Q (y-x) = 0
        rw [map_sub,e,sub_self])
    have h := quiet_iff.mp (base_quiet A.window.prep small) s
    rw [map_sub,zero,zero_sub,neg_eq_zero] at h
    exact kill_else A.window.prep hz s sn h
  by_cases big : 2 ≤ finrank K (defects a η T v)
  · obtain ⟨y,hy,e⟩ := (supported_projection A fixed hf wn drop big).ge mem
    obtain ⟨s,sn,zero⟩ := generic_escape A.window hf wn
    apply common y e s sn
    have vanish : words a η s * y = 0 := by
      funext i
      by_cases off : words a η w.val i = 0
      · rw [Pi.mul_apply,zero i off,zero_mul];rfl
      have yi := (mul_eq_zero.mp (congrFun (show words a η w.val * y = 0 from hy.2) i)).resolve_left off
      rw [Pi.mul_apply,yi,mul_zero];rfl
    change gammaOut a (words a η s * y) = 0
    rw [vanish,map_zero]
  have rn : w.val ≠ 0 := fun e => wn (Subtype.ext e)
  obtain ⟨g,hg,out⟩ := covers_slice S A.window.line (coordinateHyperplane w.val)
    (Nat.add_right_cancel (hyper_dim _ rn)) ⟨f,ft⟩ (Submodule.span K {f})
    ((finrank_span_singleton (A.window.center _ hf).1).le.trans (by decide))
  have gn := (A.window.center g hg.1).1
  have sub : values (globalDefect a η) v g ≤ defects a η T v := in_values hg
  have eq := Submodule.eq_of_le_of_finrank_le sub
    ((Nat.le_of_lt_succ (Nat.lt_of_not_ge big)).trans_eq (A.band.values_dim g hg.1).symm)
  obtain ⟨u,hu,e⟩ := eq.ge mem
  have apart : f ∉ Submodule.span K {g} := by
    intro h
    have e := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      (by rw [finrank_span_singleton gn,finrank_span_singleton (A.window.center _ hf).1])
    exact out (e.ge (Submodule.mem_span_singleton_self _))
  obtain ⟨s,sn,sg⟩ := unit_separate f g apart
  exact common (words a η v * u) e s (by rw [dotProduct_comm,sn];exact one_ne_zero)
    (kill A.window.prep hu v s ((dotProduct_comm _ _).trans sg))

theorem quiet_fixed [IsAlgClosed K] (rect : RectBound K 3 33)
    (A : Jump a η S 4 v) (hr : Fintype.card I = 39)
    {D : Submodule K (Maps K)} (fixed : Settled a η S D)
    (small : ∀ f ∈ S, finrank K (projectedMaps a η f) ≤ 4) :
    lifted a η S v ≤ quiet a η := by
  apply control _ (base_quiet A.window.prep)
  intro f hf z hz
  obtain ⟨w,wn,d⟩ := evaluation_drop rect A.window hr le_rfl hf (small _ hf)
  exact killed_lift A fixed hf w wn d z hz

end
end Length39.Four

#print axioms Length39.Four.quiet_fixed
