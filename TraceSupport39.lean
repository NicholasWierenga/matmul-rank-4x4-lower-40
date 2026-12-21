module

public import TestSupport39
public import OutputLine39

@[expose] public section

/-! At projected equality, a line of evaluated output columns
among the zero labels contains at most three labels. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

variable {G : Set I}
open scoped Classical

theorem proportional_support (prep : Prepared a η) (hr : Fintype.card I = 39)
    (big : finrank K (chartSpan a η f) = 26) (fn : f ≠ 0)
    (w : coordinateHyperplane f) (wn : w ≠ 0) (off : ∀ i ∈ G, words a η w.val i = 0)
    (B : M4 K) (prop : ∀ i ∈ G, ∃ c : K, a.W i = c • B) : G.ncard ≤ 3 := by
  let H := coordinateHyperplane f
  let _ : AddCommGroup (Dual K H) := LinearMap.addCommGroup
  let E : Dual K H →ₗ[K] K := LinearMap.applyₗ w
  have onto : Function.Surjective E := by
    obtain ⟨b,hb⟩ := exists_dotProduct_eq_one w.val (fun e => wn (Subtype.ext e))
    intro c
    refine ⟨c • (dotProductBilin K K b).domRestrict H,?_⟩
    change c • (b ⬝ᵥ w.val) = c
    rw [hb,smul_eq_mul,mul_one]
  have dim : finrank K E.ker ≤ 2 := by
    have eq := E.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,Subspace.dual_finrank_eq,
      show finrank K H = 3 from Nat.add_right_cancel (hyper_dim f fn)] at eq
    omega
  let T : Dual K H →ₗ[K] Space K H :=
    { toFun := fun l => l.smulRight B.vecMulLinear
      map_add' := by
        intro l m
        apply LinearMap.ext
        intro x
        exact add_smul (l x) (m x) B.vecMulLinear
      map_smul' := by
        intro c l
        apply LinearMap.ext
        intro x
        exact mul_smul c (l x) B.vecMulLinear }
  have rn : w.val ≠ 0 := fun h => wn (Subtype.ext h)
  apply support_bound prep hr big rn off (E.ker.map T) ((Submodule.finrank_map_le _ _).trans dim)
  intro i hi
  obtain ⟨c,hc⟩ := prop i hi
  let l := ((LinearMap.proj i).comp (words a η)).comp H.subtype
  refine ⟨c • l,?_,?_⟩
  · change c • words a η w.val i = 0
    rw [off _ hi,smul_zero]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro b
  change (c • words a η u.val i) • (b ᵥ* B) = readAt u.val b (dualTest a η (Pi.single i 1))
  rw [atom,hc,vecMul_smul,smul_eq_mul,mul_comm,mul_smul]

theorem line_support [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (reg : RegularOutput a f) (big : finrank K (chartSpan a η f) = 26) (fn : f ≠ 0)
    (w : coordinateHyperplane f) (wn : w ≠ 0) (off : ∀ i ∈ G, words a η w.val i = 0)
    (L : Submodule K (V K)) (low : finrank K L ≤ 1)
    (inL : ∀ j ∈ G, a.W j *ᵥ f ∈ L) : G.ncard ≤ 3 := by
  rcases G.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · rw [h,Set.ncard_empty];decide
  rcases output_split reg L low inL i hi with same|cols
  · exact proportional_support prep hr big fn w wn off _ same
  have d : finrank K L = 1 := le_antisymm low
    (Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨_,inL i hi,reg.live i⟩))
  exact off_line prep hr (fun e => wn (Subtype.ext e)) off L d cols

end
end Length39.Projected
