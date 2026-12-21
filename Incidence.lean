module

public import Directions

@[expose] public section

/-! A nonzero value of a rank-one symmetrizer cannot be blocked
at its own row. Distinct kernel directions thus have distinct image lines. -/
namespace Rank38
open MMRank Module Projection44 Rank344
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]

variable {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F} {M : U →ₗ[K] X →ₗ[K] S}
variable (m : Model B M) (d : Directions B M)
include m d


omit [FiniteDimensional K X] in
theorem image_line (i : ℕ) : finrank K (M.flip (d.x i)).range = 1 := by
  have cap := (Submodule.finrank_mono (range_blocked (m.joint _) (d.same i))).trans (d.good i).2
  exact le_antisymm cap (range_pos B M m _ (d.nz i))

omit [FiniteDimensional K X] in
theorem image_single (i : ℕ) (w : U) (h : M w (d.x i) ≠ 0) :
    Submodule.span K {M w (d.x i)} = (M.flip (d.x i)).range :=
  Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨w,rfl⟩)
    (by rw [image_line m d i,finrank_span_singleton h])

omit [FiniteDimensional K X] in
theorem live (i : ℕ) (w : U) (h : M w (d.x i) ≠ 0) :
    M w (d.x i) ∉ blocked B w := by
  intro he
  have sub : (M.flip (d.x i)).range ≤ blocked B w :=
    (image_single m d i w h).symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
  apply m.free _ (finrank_span_singleton h)
  intro v
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply mem_blocked.mpr
  intro z
  change B z v (M.flip (d.x i) w) = 0
  rw [m.joint _ z v w]
  exact mem_blocked.mp (sub ⟨v,rfl⟩) z

omit [FiniteDimensional K X] in
theorem separate (i j : ℕ) (h : i ≠ j) (w : U) (hi : M w (d.x i) ≠ 0) :
    M w (d.x i) ∉ (M.flip (d.x j)).range := by
  intro he
  have sub : (M.flip (d.x i)).range ≤ (M.flip (d.x j)).range :=
    (image_single m d i w hi).symm.le.trans ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
  exact live m d i (d.u j) (d.apart j i h.symm)
    (range_blocked (m.joint _) (d.same j) (sub ⟨d.u j,rfl⟩))

abbrev pairSpan (i j : ℕ) := Submodule.span K {d.x i} ⊔ Submodule.span K {d.x j}

omit m [FiniteDimensional K U] [FiniteDimensional K S] in
theorem pair_dimension (i j : ℕ) (h : i ≠ j) : finrank K (pairSpan d i j) = 2 := by
  have out : d.x j ∉ Submodule.span K {d.x i} := by
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    apply d.apart i j h
    rw [← hc,map_smul,d.same,smul_zero]
  rw [pairSpan,Submodule.finrank_sup_span_singleton out,finrank_span_singleton (d.nz i)]

omit [FiniteDimensional K X] in
theorem outside_pair_span (i j k : ℕ) (h : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    d.x k ∉ pairSpan d i j := by
  intro he
  obtain ⟨_,hi,_,hj,e⟩ := Submodule.mem_sup.mp he
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hi
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hj
  have eq := d.same k
  rw [← e,map_add,map_smul,map_smul] at eq
  by_cases h0 : c = 0
  · rw [h0,zero_smul,zero_add] at eq
    have hr := (smul_eq_zero.mp eq).resolve_right (d.apart _ _ kj)
    apply d.nz k
    rw [← e,h0,hr,zero_smul,zero_smul,add_zero]
  apply separate m d i j h _ (d.apart _ _ ki)
  apply (Submodule.smul_mem_iff _ h0).mp
  rw [eq_neg_of_add_eq_zero_left eq]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ ⟨d.u k,rfl⟩)

end
end Rank38
