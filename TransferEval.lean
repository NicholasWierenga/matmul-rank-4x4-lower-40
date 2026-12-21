module

public import Observe

@[expose] public section

/-! Transfer injectivity at the chosen row to all centers in the
open set on which the raw screen remains injective. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {t : V K}

omit [Fintype I] in
theorem project_chart {R : Test K} (right : J * R = 1) (hf : J *ᵥ f = 0) (v : P3 K) :
    rowProject t f (v ᵥ* J) ᵥ* R = (t ⬝ᵥ f) • v := by
  have orth : f ⬝ᵥ (v ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,hf,dotProduct_zero]
  rw [project_in t orth,smul_vecMul,vecMul_vecMul,right,vecMul_one]

theorem raw_action {h : I → Kˣ} {R : Test K} (rd : Ready (a.rescale h) η J R f)
    (fn : f ≠ 0) (T : JJ (a.rescale h) η J) {z : I → K} (hz : z ∈ atZ a η f)
    (x y : V K) (hx : x ∈ coordinateHyperplane f) (hy : y ∈ coordinateHyperplane f) :
    T.val (x ᵥ* R) ᵥ* block a η z y = T.val (y ᵥ* R) ᵥ* block a η z x := by
  rw [← chart_image f fn J R rd.core.hR rd.hf] at hx hy
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMul,vecMul_vecMul,
    rd.core.hR,vecMul_one,vecMul_one]
  let w := changeWords _ _ _ _ _ _ fn rd ⟨z,hz⟩
  have e := congrArg Subtype.val (T.property w q p)
  change T.val p ᵥ* second (a.rescale h) η J w q = T.val q ᵥ* second (a.rescale h) η J w p at e
  unfold w at e
  rw [block_chart,block_chart] at e
  exact e

theorem observed_inj {h : I → Kˣ} {R : Test K} (rd : Ready (a.rescale h) η J R f)
    (fn : f ≠ 0) (tn : t ⬝ᵥ f ≠ 0)
    (obs : observable (X:=NullRows (u ᵥ* J) t) (Y:=AlternatingTarget K) (projectedTest a η t) (screen a η (u ᵥ* J) t) f) :
    Function.Injective (jRows (a.rescale h) η J u) := by
  suffices kill : ∀ T : JJ (a.rescale h) η J, T.val u = 0 → T = 0 from
    fun X Y e => sub_eq_zero.mp (kill (X-Y) (sub_eq_zero.mpr e))
  intro T hT
  let X := T.val.comp (R.vecMulLinear.comp (rowProject t f))
  have Xr : X (u ᵥ* J) = 0 := by
    change T.val (rowProject t f (u ᵥ* J) ᵥ* R) = 0
    rw [project_chart rd.core.hR rd.hf,map_smul,hT,smul_zero]
  have Xt : X t = 0 := by
    simp only [X,LinearMap.comp_apply,project_zero,map_zero]
  let Y : NullRows (u ᵥ* J) t := ⟨X,Xr,Xt⟩
  have zero : Y = 0 := by
    apply obs Y
    rw [projected_ker _ _ _ _ tn]
    intro z hz
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro p
    apply LinearMap.ext
    intro q
    have inc (x : V K) : rowProject t f x ∈ coordinateHyperplane f := by
      rw [← row_range _ _ tn]
      exact ⟨x,rfl⟩
    exact sub_eq_zero.mpr (raw_action rd fn T hz _ _ (inc p) (inc q))
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have e : T.val (rowProject t f (v ᵥ* J) ᵥ* R) = 0 :=
    DFunLike.congr_fun (congrArg Subtype.val zero) (v ᵥ* J)
  rw [project_chart rd.core.hR rd.hf,map_smul] at e
  exact (smul_eq_zero.mp e).resolve_left tn

end
end Five39
