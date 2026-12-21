module

public import CleanRows40

@[expose] public section

/-! The generic-chart rank bound in the case of four physical maps. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace CleanRows
open High39.Growth SixRow High39.Tests Length39.Projected
open scoped Classical

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem quotient_rank (prep : Prepared a η) (full : 4 ≤ finrank K (fullZ a η))
    (d : finrank K (planeValues a η) = 4) (rn : r ≠ 0)
    (i : I) (hi : Reads a η i) (zi : words a η r i = 0) (si : words a η s i = 0) :
    finrank K (nextImage a η r s).range ≤ 1 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let U := (normalizedRead a η r).range
  have small : finrank K (planeValues a η ⧸ U) ≤ 2 := by
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=planeValues a η)
      (normalizedRead a η r)
    rw [normal_kernel,show finrank K (V K) = 4 by simp [V]] at eq
    have cap := response_two prep (by omega) r rn
    have dim := (response a η r).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at dim
    unfold U
    rw [Submodule.finrank_quotient]
    omega
  by_contra! big
  have onto : Function.Surjective (nextImage a η r s) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (small.trans big)
  obtain ⟨T,hT⟩ := hi
  have kill (x : V K) : T (normalizedRead a η r x) = 0 := by rw [hT,zi,zero_smul]
  have zero (y : planeValues a η) : T y = 0 := by
    obtain ⟨x,hx⟩ := onto (U.mkQ y)
    have eq : U.mkQ (y - normalizedRead a η s x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    have h := kills_image T kill _ eq
    rwa [map_sub,hT,si,zero_smul,sub_zero] at h
  obtain ⟨p,hp⟩ := unit_row prep
  apply (prep.hn i).2.2
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  apply LinearMap.ext
  intro x
  have h := zero (normalizedRead a η p x)
  rw [hT,hp,Pi.one_apply,one_smul] at h
  exact h

theorem few [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (full : 4 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 4)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i)
    (i : I) (zi : words a η r i = 0) : (outsideClass a η r i).ncard ≤ 3 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨s,si,live⟩ := common_cut prep i
  let L := coordinateOrthogonal (nextImage a η r s).ker
  have low : finrank K L ≤ 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    have e := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
      (V₂:=planeValues a η ⧸ (normalizedRead a η r).range) (nextImage a η r s)
    rw [show finrank K (V K) = 4 by simp [V]] at e
    have h := quotient_rank prep full d rn i (read i zi) zi si
    exact (show ∀ k j : ℕ, k + j = 4 → k ≤ 1 → 4-j ≤ 1 by omega) _ _ e h
  obtain ⟨H,hH,dh⟩ := extend_line L low
  apply off_line prep hr rn (fun _ h => h.1) H dh
  intro j hj
  apply (mem_matricesInto _ _).mpr
  exact le_trans ((mem_matricesInto _ _).mp (in_line j (read j hj.1) hj.1 (live j hj.2))) hH

theorem no_support [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (full : 4 ≤ finrank K (fullZ a η)) (hi : finrank K (planeValues a η) = 4)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i) :
    finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) = 0 := by
  apply Four.no_support
  intro p core
  by_contra pn
  let prep := A.win.prep
  let G := ZeroSet a η r
  have big : ¬ G.ncard ≤ 3 := fun h => pn (no_three a G h p core)
  obtain ⟨i,hi'⟩ := Set.nonempty_iff_ne_empty.mpr
    (show G ≠ ∅ from fun e => big (by rw [e,Set.ncard_empty];decide))
  obtain ⟨u,hu⟩ := unit_row prep
  have expr (j : I) (hj : words a η r j = 0) :
      (u ⬝ᵥ p) • pts a η j = p := by
    have small := few prep A.size full hi rn read j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (on_axis prep j hj small pn core)
    have one : u ⬝ᵥ pts a η j = 1 := (words_apply _ _ _ _).symm.trans (congrFun hu j)
    have e : u ⬝ᵥ p = c := by rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one]
    rw [e,hc]
  have un : u ⬝ᵥ p ≠ 0 := fun h => pn ((expr i hi').symm.trans (by rw [h,zero_smul]))
  apply big
  apply Four.small_class rect A i hi'
  intro j hj v
  have eq := smul_right_injective (M:=V K) un ((expr i hi').trans (expr j hj).symm)
  rw [words_apply,words_apply,eq]


end CleanRows

open High39.Tests Length39.Projected
theorem regular_chart [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (full : 4 ≤ finrank K (fullZ a η)) (hi : finrank K (planeValues a η) = 4)
    (low : finrank K (dualTest a η).range ≤ 25) (hf : f ∈ S) (gen : PairFree a η f) :
    RegularAt a η f := by
  intro v vn hv
  by_contra! bad
  let w : coordinateHyperplane f := ⟨v,hv⟩
  have wn : w ≠ 0 := fun h => vn (congrArg Subtype.val h)
  have small := Four.row_supported_one rect A hf w wn
  obtain ⟨positive,mem⟩ := CleanRows.force A full hi low (r:=v) ⟨vn,bad⟩ small
  have read := fun i h => CleanRows.read A full rect hf gen low hi i (mem i h)
  rw [CleanRows.no_support A rect full hi vn read] at positive
  omega

theorem five_chart [Infinite K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 5) (hi : finrank K (planeValues a η) = 4)
    (low : finrank K (dualTest a η).range ≤ 25) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧ ∀ f ∈ T, RegularAt a η f := by
  obtain ⟨L,ol,nl,gen⟩ := pair_open A.win.prep
  exact ⟨S ∩ L,A.win.line.inter ol,meet_open _ _ A.win.line ol A.win.live nl,
    fun _ h => h.1,fun f h => regular_chart A rect (by omega) hi low h.1 (gen f h.2)⟩

end
end Length39
#print axioms Length39.five_chart
