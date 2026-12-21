module

public import GoodFive
public import FiveDirections

@[expose] public section

/-! At a center of second dimension five the first conductor has
dimension three. Its projected physical span is the entire joint
symmetrizer, of dimension four. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)
open Rank344
variable (η : V K) (J : Chart K)

abbrev JJ := jointSymmetrizer (family a η J)
abbrev jRows : P3 K →ₗ[K] JJ a η J →ₗ[K] V K := (JJ a η J).subtype.flip

def embH (hη : η ≠ 0) : projected a η J →ₗ[K] JJ a η J :=
  (evaluatedRows a η J).flip.codRestrict _ (fun C =>
    Projection44.joint a η J hη (show rowLinearEquiv C.val ∈ H a η J from ⟨C.val,C.property,rfl⟩))

theorem embH_inj (hη : η ≠ 0) : Function.Injective (embH a η J hη) :=
  fun _ _ he => Subtype.ext (rowLinearEquiv.injective (congrArg Subtype.val he))

theorem eval_embH (hη : η ≠ 0) (u : P3 K) (C : projected a η J) :
    jRows a η J u (embH a η J hη C) = evalH a η J u C := by
  rw [← evaluatedRows_apply]
  rfl

variable (R : Test K) (f : V K) [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38) (mx : Maximal a η)
variable (safe : safeAmple (pts a η) J) (hz : finrank K (Z3 a η J) = 5)
include rd hr mx safe hz

theorem data5 : RowData (X:=JJ a η J) (family a η J) (jRows a η J) := by
  have fr := rd.core
  have sum := (budget _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  exact ⟨by simp [P3],by simp [V],fun x => x.property,fun _ _ he => Subtype.ext he,
    Five39.no_common _ _ _ _ _ rd hr mx safe (by omega) (by omega),
    good_at_five _ _ _ _ _ rd hr mx safe hz,
    at_most_two _ _ _ _ fr (by omega)⟩

theorem dimensions5 : finrank K (D3 a η J) = 3 ∧ finrank K (projected a η J) = 4 ∧
    finrank K (JJ a η J) = 4 := by
  have fr := rd.core
  have data := data5 _ _ _ _ _ rd hr mx safe hz
  have sum := (budget _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  have dat : RowData (family a η J) (evaluatedRows a η J) := by
    exact ⟨data.ud,data.sd,fun C => (embH a η J fr.hη C).property,
      fun _ _ he => Subtype.ext (rowLinearEquiv.injective he),data.free,data.good,data.cap⟩
  obtain ⟨u,hu⟩ := good_at_five _ _ _ _ _ rd hr mx safe hz
  have low := dat.good_small _ _ u hu
  unfold linesAt at low
  rw [evaluatedRows_apply] at low
  have hlt := rank_gap a η J fr.hη (no_plane_five _ _ _ _ _ rd hr hz.le) fr.h1 (by omega)
    u hu.1 low
  have sub := LinearMap.finrank_le_finrank_of_injective (embH_inj a η J fr.hη)
  have high := data.dimension _ _
  omega

end
end Five39
