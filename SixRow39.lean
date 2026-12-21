module

public import OccupiedCode39

@[expose] public section

/-! Some input on each chart evaluates the physical maps with
rank at least three. Otherwise a two-dimensional cut would
multiply all six words into a single six-dimensional code. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


theorem wide_label (a : Square K I) (hr : Fintype.card I = 39) :
    ∃ i : I, 2 ≤ rowRank a i := by
  by_contra! bad
  have le : ∑ i, finrank K (rowImage a i ⊤) ≤ ∑ _i : I, 1 := by
    apply Finset.sum_le_sum
    intro i _
    exact (image_le a i ⊤).trans (Nat.le_of_lt_succ (bad i))
  have d := (crossed a ⊤).trans le
  simp [V,hr] at d

theorem six_row [Infinite K] (G : Window a η S 6) (hr : Fintype.card I = 39) (hf : f ∈ S) :
    ∃ w : coordinateHyperplane f, w ≠ 0 ∧ 3 ≤ finrank K (chartRow a η f w).range := by
  obtain ⟨i,wide⟩ := wide_label a hr
  obtain ⟨p,_,_,_,_,lp,_,pf,_⟩ := pair_of_units G hr hf
  let b : coordinateHyperplane f := ⟨p,(dotProduct_comm f p).trans pf⟩
  let M := dirs a η f
  let N := atZ a η f
  let L := (a.V i).vecMulLinear.range
  have dim : finrank K M = 3 :=
    (Submodule.equivMapOfInjective _ (words_injective a η G.prep.hη)
      (coordinateHyperplane f)).finrank_eq.symm.trans (Nat.add_right_cancel
        (hyper_dim _ (G.center _ hf).1))
  have d := dim_cut M i ⟨_,⟨_,b.property,rfl⟩,lp i⟩
  have ne : cut M i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  have dn : finrank K N = 6 := G.dim f hf
  have hi : 2 ≤ finrank K L := wide
  have lo := coordinate_product_growth_of_noZeroDivisors (cut M i) N ne
    (Submodule.one_le_finrank_iff.mp (by omega)) (fun m hm =>
      alive_product G b lp m ((mem_cut M i m).mp hm).1)
  by_contra! all
  have sub : cut M i * N ≤ smallCode a η L := by
    apply Submodule.mul_le.mpr
    intro m hm z hz
    obtain ⟨⟨w,hw,rfl⟩,zero⟩ := (mem_cut M i m).mp hm
    let q : coordinateHyperplane f := ⟨w,hw⟩
    by_cases wn : q = 0
    · rw [show w = 0 from congrArg Subtype.val wn,map_zero,zero_mul]
      exact Submodule.zero_mem _
    obtain ⟨eq,two⟩ := occupied_code G hf b lp q wn (Nat.le_of_lt_succ (all q wn))
    let R := coordinateOrthogonal (chartRow a η f q).range
    have missing : ¬ active (smallCode a η R) i := by
      rintro ⟨x,hx,xn⟩
      obtain ⟨y,_,rfl⟩ := eq.ge hx
      exact xn (by change words a η w i * y i = 0;rw [zero,zero_mul])
    have le : L ≤ R := (mem_matricesInto _ _).mp (missing_rows a η G.prep.hη
      G.prep.hreg R two.le i missing)
    rw [Submodule.eq_of_le_of_finrank_le le (two.le.trans hi),← eq]
    exact ⟨z,hz,rfl⟩
  have cap := (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le
    (a.betaOnLinearInto (coordinateHyperplane η)) (smallRows η L)).trans (smallRows_dim η G.prep.hη L))
  have h6 : finrank K (cut M i * N) ≤ 6 := cap.trans
    ((show ∀ t : ℕ, 2 ≤ t → (4-t)*3 ≤ 6 by intros;omega) _ hi)
  omega

end
end Length39.Section
#print axioms Length39.Section.six_row
