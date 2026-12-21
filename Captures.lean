module

public import FourFull

@[expose] public section

/-! Two projections suffice to capture every full column map at
a single good row. A center through the row of the first projection
inherits all of its full response values. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace Located
variable (D : Located a η f)

theorem act (v : P3 K) (x : V K) :
    response a η D.row (D.c.op v x) = response a η (v ᵥ* D.J) x := by
  apply LinearMap.ext
  intro z
  change D.c.op v x ᵥ* realize a η z (D.u ᵥ* D.J) = x ᵥ* realize a η z (v ᵥ* D.J)
  rw [← compare_realize _ _ D.h,← compare_realize _ _ D.h,D.c.second_action]

theorem charts (x : V K) (hx : f ⬝ᵥ x = 0) : ∃ v : P3 K, v ᵥ* D.J = x := by
  have fn : f ≠ 0 := by
    intro e
    obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 38)
      (square_bound a))
    exact D.rd.hw i (by simp [e])
  have h : x ∈ D.J.vecMulLinear.range := by
    rw [chart_image f fn _ _ D.rd.core.hR D.rd.hf]
    exact hx
  exact h

theorem holds (x : V K) (hx : f ⬝ᵥ x = 0) :
    (response a η x).range ≤ (response a η D.row).range := by
  obtain ⟨v,rfl⟩ := D.charts _ hx
  rintro _ ⟨y,rfl⟩
  exact ⟨_,D.act _ _⟩

end Located

def Captures (a : Square K I) (η r : V K) : Prop :=
  ∀ x : V K, (response a η x).range ≤ (response a η r).range

theorem combine_rows (D : Located a η f) (E : Located a η g)
    (out : g ∉ Submodule.span K {f}) (orth : g ⬝ᵥ D.row = 0) :
    Captures a η E.row := by
  obtain ⟨x,nz,hx⟩ := separate_row _ _ out
  have hf : f ⬝ᵥ x = 0 := hx _ (Submodule.subset_span (Set.mem_singleton _))
  have sub := (D.holds x hf).trans (E.holds _ orth)
  intro y
  let c := (g ⬝ᵥ y) / (g ⬝ᵥ x)
  have hg : g ⬝ᵥ (y - c • x) = 0 := by
    unfold c
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  rintro _ ⟨p,rfl⟩
  have h : response a η (y - c • x) p ∈ (response a η E.row).range :=
    E.holds _ hg ⟨p,rfl⟩
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at h
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c (sub ⟨p,rfl⟩))).mp h

theorem captures [IsAlgClosed K] (G : Window a η S 5) (hr : Fintype.card I = 38)
    (mx : Maximal a η) :
    ∃ g ∈ S, ∃ E : Located a η g, Captures a η E.row := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨D⟩ := locate G hr mx hf
  obtain ⟨g,hg,out,orth,_⟩ := second_center G hf _ _ D.rn D.rn (D.orth _) (D.orth _)
  obtain ⟨E⟩ := locate G hr mx hg
  exact ⟨g,hg,E,combine_rows D E out orth⟩

end
end Five39
