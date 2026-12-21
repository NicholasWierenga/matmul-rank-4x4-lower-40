module

public import NextRank

@[expose] public section

/-! At most two columns survive off any selected label direction.
Two different directions suffice to cover the zero set. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {R : Test K}

omit [Fintype I] in
theorem extend_line (L : Submodule K (V K)) (d : finrank K L ≤ 1) :
    ∃ H : Submodule K (V K), L ≤ H ∧ finrank K H = 1 := by
  by_cases e : finrank K L = 1
  · exact ⟨L,le_rfl,e⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V K)
  exact ⟨_,(Submodule.finrank_eq_zero.mp (show finrank K L = 0 by omega)).le.trans bot_le,
    finrank_span_singleton hx⟩

def away (a : Square K I) (η r s : V K) :=
  {j | words a η r j = 0 ∧ words a η s j ≠ 0}

theorem at_most_two_away [Infinite K] (prep : Prepared a η) (hr : Fintype.card I = 38)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i)
    (i : I) (zi : words a η r i = 0) (si : words a η s i = 0) :
    (away a η r s).ncard ≤ 2 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let L := coordinateOrthogonal (nextImage a η r s).ker
  have low : finrank K L ≤ 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    have e := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
      (V₂:=planeValues a η ⧸ (normalizedRead a η r).range) (nextImage a η r s)
    rw [show finrank K (V K) = 4 by simp [V]] at e
    have h := next_rank prep many d rn i (read i zi) zi si
    exact (show ∀ k j : ℕ, k + j = 4 → k ≤ 1 → 4-j ≤ 1 by omega) _ _ e h
  obtain ⟨H,hH,dh⟩ := extend_line L low
  have hn : a.rotate.rotate.toCoefficients.NonzeroTerms := fun j =>
    ⟨(prep.hn j).2.2,(prep.hn j).1,(prep.hn j).2.1⟩
  apply Square39.line_count a.rotate.rotate hn hr.le _ H dh
  intro j hj
  apply (mem_matricesInto _ _).mpr
  exact le_trans ((mem_matricesInto _ _).mp (in_line j (read j hj.1) hj.1 hj.2)) hH

theorem at_most_four_zero [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i) :
    {i | words a η r i = 0}.ncard ≤ 4 := by
  let G := {i | words a η r i = 0}
  by_cases same : ∀ i ∈ G, ∀ j ∈ G, ∀ m ∈ M3 a η J, m i = m j
  · exact (plane_missing38 a η J R f rd hr G same).trans (by decide)
  push Not at same
  obtain ⟨i,hi,j,hj,_,⟨v,rfl⟩,ne⟩ := same
  let x := v ᵥ* J
  let w := words a η x
  have sep : w i ≠ w j := ne
  have fr := rd.core
  have prep : Prepared a η := ⟨fr.hη,fr.hgen,fr.hreg,rd.nonzero,M_sub _ _ _ fr.h1,fr.hnz,rd.hdir⟩
  obtain ⟨p,hp⟩ := unit_row prep
  let s := fun i => x - w i • p
  have eq (l k : I) : words a η (s l) k = w k - w l := by
    unfold s
    rw [map_sub,map_smul,hp,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  have bound (l : I) (hl : l ∈ G) : (away a η r (s l)).ncard ≤ 2 :=
    at_most_two_away prep hr many d rn read l hl (by rw [eq,sub_self])
  have sub : G ⊆ away a η r (s i) ∪ away a η r (s j) := by
    intro k hk
    by_cases e : w k = w i
    · exact Or.inr ⟨hk,by rw [eq,e];exact sub_ne_zero.mpr sep⟩
    exact Or.inl ⟨hk,by rw [eq];exact sub_ne_zero.mpr e⟩
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (bound i hi) (bound j hj)))

end
end High39
