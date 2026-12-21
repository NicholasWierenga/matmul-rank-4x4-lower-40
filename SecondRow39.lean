module

public import ProjectedReadings

@[expose] public section

/-! Every direction cut in the chart meets an injective row
outside the chosen blocked direction. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

namespace Drop
variable [IsAlgClosed K] {w : coordinateHyperplane f} (B : Drop a η S f w)
include B


theorem common_live : ∃ p : coordinateHyperplane f, Live a η p.val := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units B.window B.size B.center
  exact ⟨⟨p,(dotProduct_comm _ _).trans pf⟩,live⟩

theorem good_cut (i : I) : ∃ u : coordinateHyperplane f, words a η u.val i = 0 ∧
    (rowQ a η f u).ker = ⊥ ∧ u.val ∉ Submodule.span K {w.val} := by
  let H := coordinateHyperplane f
  let L := ((LinearMap.proj i).comp (words a η)).comp H.subtype
  obtain ⟨p,live⟩ := B.common_live
  have ln : L p ≠ 0 := live i
  have onto : Function.Surjective L := by
    intro c
    exact ⟨(c/L p) • p,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ln]⟩
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=K) L
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,
    show finrank K H = 3 from B.theory.dx] at dim
  obtain ⟨u,hu,_,inj⟩ := avoids_plane B.theory B.dim L.ker (Nat.add_left_cancel dim)
  refine ⟨u,hu,inj,?_⟩
  intro mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  have same : c • w = u := Subtype.ext hc
  apply B.kernel
  apply eq_bot_iff.mpr
  intro x hx
  have z : x ∈ (rowQ a η f u).ker := by
    apply LinearMap.mem_ker.mpr
    rw [← same,map_smul,LinearMap.smul_apply,LinearMap.mem_ker.mp hx,smul_zero]
  exact inj.le z

theorem separating (i : I) (hi : words a η w.val i = 0) :
    ∃ R : Value a η f →ₗ[K] K, (rowQ a η f w).range ≤ R.ker ∧
      finrank K R.ker ≤ 4 ∧
      ∀ u : coordinateHyperplane f, words a η u.val i = 0 → (rowQ a η f u).range ≤ R.ker := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  obtain ⟨R,hR⟩ := B.readings i hi
  have vanish (u : coordinateHyperplane f) (hu : words a η u.val i = 0) :
      (rowQ a η f u).range ≤ R.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [hR,hu,zero_mul])
  refine ⟨R,vanish w hi,?_,vanish⟩
  obtain ⟨p,hp⟩ := B.common_live
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (B.regular.live i)
  have nz : R.ker ≠ ⊤ := by
    intro eq
    have z : R (rowQ a η f p x) = 0 := LinearMap.mem_ker.mp
      (show rowQ a η f p x ∈ R.ker by rw [eq]; trivial)
    rw [hR,hx,mul_one] at z
    exact hp i z
  have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr nz)
  rw [finrank_top,B.val_dim] at d
  exact Nat.le_of_lt_succ d

end Drop
end
end Length39.Projected
