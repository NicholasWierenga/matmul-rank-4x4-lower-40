module

public import ThinSelect
public import LayerLabels
public import CommonScalar

@[expose] public section

/-! On the rank-two layer the common scalar equation contradicts
thinness or the restricted crossed rank sum. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

omit [Fintype I] in
theorem kills_composite {X Y Z : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [AddCommGroup Z] [Module K Z]
    (P : X →ₗ[K] Y) (Q : Y →ₗ[K] Z) (R : X →ₗ[K] Z)
    (low : 2 ≤ finrank K R.range) (high : finrank K P.range ≤ 2)
    (y : X) (hy : R y = 0) (py : P y ≠ 0)
    (prop : ∃ c : K, ∀ g, Q (P g) = c • R g) : P.range ≤ Q.ker := by
  obtain ⟨c,hc⟩ := prop
  by_cases cn : c = 0
  · rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,hc,cn,zero_smul]
  let B := Q.domRestrict P.range
  have inc : R.range ≤ B.range := by
    rintro _ ⟨x,rfl⟩
    exact (B.range.smul_mem_iff cn).mp ⟨⟨_,⟨x,rfl⟩⟩,hc x⟩
  have nz : B.ker ≠ ⊥ := by
    apply B.ker.ne_bot_iff.mpr
    refine ⟨⟨_,⟨y,rfl⟩⟩,?_,fun e => py (congrArg Subtype.val e)⟩
    change Q (P y) = 0
    rw [hc,hy,smul_zero]
  have pos := Submodule.one_le_finrank_iff.mpr nz
  have d := B.finrank_range_add_finrank_ker
  have l := low.trans (Submodule.finrank_mono inc)
  omega

namespace TripleRead
variable [IsAlgClosed K] (T : TripleRead a η r S)
include T

theorem impossible (hr : Fintype.card I = 38) (thin : Thin a η) : False := by
  obtain ⟨W,dw,layer⟩ := T.layer
  obtain ⟨R,le,prop⟩ := T.common_scalar W dw layer
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K)
    (V:=coordinateHyperplane η) (V₂:=P3 K) R
  rw [T.three_rows] at h
  have cap : finrank K R.ker ≤ 1 := by
    by_contra! big
    obtain ⟨i,hi⟩ := thin_select thin R.ker big
    have kill : ∀ v ∈ W, words a η v i = 0 →
        R.ker.map (middle a η i) ≤ (T.Q v).ker := by
      rintro v hv h0 _ ⟨g,hg,rfl⟩
      obtain ⟨c,hc⟩ := prop i v hv h0
      rw [LinearMap.mem_ker,hc,LinearMap.mem_ker.mp hg,smul_zero]
    exact (by decide : ¬(2:ℕ) ≤ 1) (hi.trans (T.line_bound W dw layer _ _ kill))
  have rk : 2 ≤ finrank K R.range := by omega
  have ne : R.ker ≠ ⊥ := fun e => by rw [e,finrank_bot] at h;omega
  obtain ⟨y,hy,yn⟩ := R.ker.ne_bot_iff.mp ne
  obtain ⟨i,py,hi⟩ := T.root.active_wide hr y yn
  have bound := T.rank_limit W dw layer R prop i
  have kill : ∀ v ∈ W, words a η v i = 0 →
      (middle a η i).range ≤ (T.Q v).ker := by
    intro v hv h0
    exact kills_composite (K:=K) (X:=coordinateHyperplane η) (Y:=V K) (Z:=P3 K)
      (middle a η i) (T.Q v) R rk bound y hy py (prop i v hv h0)
  exact (by decide : ¬(2:ℕ) ≤ 1) (hi.trans (T.line_bound W dw layer _ _ kill))

end TripleRead
end
end Five39

#print axioms Five39.TripleRead.impossible
