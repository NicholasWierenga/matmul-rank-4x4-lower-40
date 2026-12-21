module

public import SharedRows
public import NoCommonBlock

@[expose] public section

/-! The fixed-space alternative contradicts the budget for
symmetric maps of the projected family. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}

variable {c : I → Kˣ} {R : Test K}

theorem into_row (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f)
    (u : P3 K) (hu : f ⬝ᵥ (u ᵥ* J) = 0) :
    blocked (family (a.rescale c) η J) u ≤ (rowQ a η f ⟨u ᵥ* J,hu⟩).ker := by
  intro b hb
  let w : coordinateHyperplane f := ⟨u ᵥ* J,hu⟩
  let T : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] K :=
    (dotProductBilin K K b).comp (LinearMap.applyₗ w)
  have sub : projectedMaps a η f ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,y,rfl⟩
    have e := congrArg Subtype.val (mem_blocked.mp hb (changeWords a η f c J R fn rd ⟨z,hz⟩))
    change b ᵥ* second (a.rescale c) η J (changeWords a η f c J R fn rd ⟨z,hz⟩) u = 0 at e
    rw [block_chart] at e
    change b ⬝ᵥ (block a η z (u ᵥ* J) *ᵥ y) = 0
    rw [dotProduct_mulVec,e,zero_dotProduct]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro F
  change F.val w ⬝ᵥ b = 0
  rw [dotProduct_comm]
  exact sub F.property

namespace Setting
variable [IsAlgClosed K] (A : Setting a η S v)
include A

theorem not_settled (hr : Fintype.card I = 38)
    (one : finrank K (defects a η S v) = 1) (fixed : Settled a η S D) : False := by
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.window.center f hf
  have high (w : coordinateHyperplane f) (wn : w ≠ 0) : finrank K (rowQ a η f w).ker ≤ 1 :=
    A.high_on hr fixed hf (show w.val ≠ 0 from fun h => wn (Subtype.ext h)) w.property
  have rows : HighRows (a.rescale c) η J := by
    intro u un
    have hu : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
    refine (Submodule.finrank_mono (into_row fn rd u hu)).trans (high _ ?_)
    intro zero
    exact un (rows_inj _ _ rd.core.hR ((congrArg Subtype.val zero).trans J.vecMulLinear.map_zero.symm))
  have free : NoBlocked (a.rescale c) η J := by
    intro L dl all
    obtain ⟨b,hb,bn⟩ := L.ne_bot_iff.mp (by intro e;rw [e,finrank_bot] at dl;contradiction)
    apply Tests.no_common (K:=K) (X:=coordinateHyperplane f) (projectedMaps a η f)
      (Nat.add_right_cancel (hyper_dim _ fn)) (A.projected_physical hr one hf) high b bn
    rintro ⟨w,hw⟩
    obtain ⟨u,rfl⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge hw
    exact into_row fn rd u hw (all u hb)
  have size := (projected_dimension _ _ _ _ _ _ rd fn).trans (A.window.dim _ hf)
  have low := wide_budget rd hr (by omega) rows free
  have fr := rd.core
  have bound := (budget _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  omega

end Setting
end
end High39.Last
