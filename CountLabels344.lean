module

public import CrossDirection344

@[expose] public section

/-! Counting active labels by direction. A nonpure direction gives
at most one label and a pure one gives at most two. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable {I : Type*} [Fintype I]
    {B : Response K Y} {u : Three K} {b : V K}
    {m : I → Form K} {W : I → Output K} (d : Labels B u b m W)

abbrev Dir (m : I → Form K) := ↥(Set.range m)
def index (m : I → Form K) (i : I) : Dir m := ⟨m i,Set.mem_range_self i⟩

def bonus (B : Response K Y) (p : Form K) : ℕ := if Pure B p then 1 else 0

include d

theorem pure_count : {p : Dir m | Pure B p.val}.ncard ≤ 2 := by
  by_contra! big
  obtain ⟨⟨_,⟨i,rfl⟩⟩,⟨_,⟨j,rfl⟩⟩,⟨_,⟨k,rfl⟩⟩,hi,hj,hk,ij,ik,jk⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite _)).mp big
  have h₁ : m i ≠ m j := fun e => ij (Subtype.ext e)
  have h₂ : m i ≠ m k := fun e => ik (Subtype.ext e)
  have h₃ : m j ≠ m k := fun e => jk (Subtype.ext e)
  obtain ⟨f,σ,sn,h⟩ := (show Pure B (m i) from hi)
  apply Nat.not_lt_of_le (d.cap σ sn)
  exact (Set.two_lt_ncard_iff (Set.toFinite _)).mpr
    ⟨i,j,k,same_direction d sn h,cross_direction d sn h j k hj hk h₂ h₃,
      cross_direction d sn h k j hk hj h₁ h₃.symm,
      fun e => h₁ (congrArg m e),fun e => h₂ (congrArg m e),fun e => h₃ (congrArg m e)⟩

theorem here_count (p : Dir m) :
    Fintype.card {i : I // index m i = p} ≤ 1 + bonus B p.val := by
  let G := {i | index m i = p}
  rw [show Fintype.card {i : I // index m i = p} = G.ncard from Nat.card_eq_fintype_card.symm]
  by_cases h : Pure B p.val
  · rw [bonus,ite_eq_left h]
    obtain ⟨f,σ,sn,hf⟩ := h
    apply le_trans _ (d.cap σ sn)
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro i hi
    have eq : m i = p.val := congrArg Subtype.val (show index m i = p from hi)
    rw [← eq] at hf
    exact same_direction d sn hf
  rw [bonus,ite_eq_right h,add_zero]
  obtain ⟨j,ej⟩ := p.property
  apply le_trans _ (Set.ncard_singleton j).le
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro i hi
  have ei : m i = p.val := congrArg Subtype.val (show index m i = p from hi)
  exact Set.mem_singleton_iff.mpr (nonpure_unique d i j (ei.trans ej.symm) (by rw [ei];exact h))

theorem budget :
    2 * Fintype.card I ≤ (∑ p : Dir m, (2 + bonus B p.val)) + 2 := by
  have total : (∑ p : Dir m, Fintype.card {i : I // index m i = p}) = Fintype.card I := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (index m))
  have b : (∑ p : Dir m, bonus B p.val) ≤ 2 := by
    simp only [bonus,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have h := pure_count d
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h
    simpa using h
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => here_count d p)
  rw [total,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at l
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  omega

end
end Rect33.Five

#print axioms Rect33.Five.budget

