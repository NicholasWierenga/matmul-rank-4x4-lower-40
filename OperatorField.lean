module

public import Captures

@[expose] public section

/-! Write the chart operators as a linear family on the ambient row
space. All assertions of intrinsic meaning are on its hyperplane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace Located
variable (D : Located a η f)

def ops : V K →ₗ[K] End K (V K) := D.c.op.comp D.R.vecMulLinear

theorem ops_chart (p : P3 K) : D.ops (p ᵥ* D.J) = D.c.op p := by
  change D.c.op ((p ᵥ* D.J) ᵥ* D.R) = _
  rw [vecMul_vecMul,D.rd.core.hR,vecMul_one]

theorem ops_unit (x : V K) : D.ops D.row x = x := by
  unfold row
  rw [ops_chart,D.c.unit]

theorem seen (v : V K) (hv : f ⬝ᵥ v = 0) (x : V K) :
    response a η D.row (D.ops v x) = response a η v x := by
  obtain ⟨v,rfl⟩ := D.charts _ hv
  rw [ops_chart,D.act]

theorem common [IsAlgClosed K] (v w : V K) (x : V K) :
    D.ops v (D.ops w x) = D.ops w (D.ops v x) :=
  D.c.commute _ _ _

theorem pair [IsAlgClosed K] (v : V K) (hv : f ⬝ᵥ v = 0)
    (out : v ∉ Submodule.span K {D.row}) : OnPair a η D.row v (D.ops v) := by
  obtain ⟨w,rfl⟩ := D.charts _ hv
  rw [ops_chart]
  apply action_on_pair D.c
  refine ⟨D.c.un,?_⟩
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  exact out (Submodule.mem_span_singleton.mpr ⟨c,by rw [← hc,smul_vecMul]⟩)

theorem avoid_pair [IsAlgClosed K] :
    ∃ v w : V K, ∃ R : Submodule K (V K), f ⬝ᵥ v = 0 ∧ f ⬝ᵥ w = 0 ∧
      finrank K R + 1 = finrank K (V K) ∧ Avoids (D.ops v) (D.ops w) R := by
  obtain ⟨b,c,sl⟩ := D.c.basis
  refine ⟨_,_,_,D.orth b,D.orth c,D.c.codim,?_⟩
  rw [ops_chart,ops_chart]
  exact D.c.avoids b c sl

end Located
end
end Five39
