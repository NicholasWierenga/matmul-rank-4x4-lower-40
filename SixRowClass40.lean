module

public import SixRowBudget40

@[expose] public section

/-! The quotient argument from NextRank and ReadClass39 in
dimension four. A common vanishing label leaves only one
dimension free in the two-dimensional response quotient. -/

namespace Length39.SixRow
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f r s v : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem quotient_rank (prep : Prepared a η) (full : finrank K (fullZ a η) = 6)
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
    (full : finrank K (fullZ a η) = 6) (d : finrank K (planeValues a η) = 4)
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

end
end Length39.SixRow
#print axioms Length39.SixRow.few
