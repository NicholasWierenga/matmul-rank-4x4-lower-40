module

public import CoupledRead40

@[expose] public section

/-! The two missing dimensions must occur on the zeros of the first drop. They represent both defects and form an invariant subspace of words. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

namespace Coupled
variable (P : Coupled a η S v D f g r s)

abbrev mult (a : Square K I) (η r : V K) := LinearMap.mulLeft K (words a η r)
abbrev I₀ := P.join.range.map (mult a η r)
abbrev N := P.join.range ⊓ (mult a η r).ker

theorem at_most [IsAlgClosed K] : finrank K P.I₀ ≤ 7 := by
  let Q := (B0 a η).mkQ
  have le : P.I₀.map Q ≤ Submodule.span K {P.right.q} := by
    rintro _ ⟨_,⟨_,⟨w,rfl⟩,rfl⟩,rfl⟩
    change (B0 a η).mkQ (words a η r * P.join w) ∈ _
    rw [P.law]
    have zero : w.2.1.val ⬝ᵥ r = 0 := (dotProduct_comm w.2.1.val r).trans (show r ⬝ᵥ w.2.1.val = 0 from w.2.1.property)
    change (w.2.1.val ⬝ᵥ r) • P.left.q + (w.2.2.val ⬝ᵥ r) • P.right.q ∈ _
    rw [zero,zero_smul,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have first := (Submodule.finrank_mono le).trans_eq (finrank_span_singleton P.right.qn)
  have sub : P.I₀ ⊓ Q.ker ≤ B0 a η := by unfold Q;rw [Submodule.ker_mkQ];exact inf_le_right
  have rest : finrank K ↥(P.I₀ ⊓ Q.ker : Submodule K (I → K)) ≤ 6 := by
    apply P.bound _ sub
    intro z hz b
    obtain ⟨G,hG,hD⟩ := P.reader b
    rw [← hG z (sub hz)]
    obtain ⟨y,hy,e⟩ := hz.1
    rw [← e]
    exact ⟨⟨_,hD ⟨y,hy,rfl⟩⟩,rfl⟩
  exact (count_kernel Q P.I₀).ge.trans (Nat.add_le_add first rest)

theorem proj_in (z : I → K) (hz : z ∈ P.join.range) (u : V K) :
    (B0 a η).mkQ (words a η u * z) ∈ P.pairCode.range := by
  obtain ⟨w,rfl⟩ := hz
  exact ⟨_,(P.law _ u).symm⟩

include P in
theorem separate {y : I → K} (hy : y ∈ B0 a η) (zero : words a η r * y = 0) : y = 0 := by
  have wn : words a η r ≠ 0 := fun h => P.left.rn
    (words_injective _ _ P.sys.jump.window.prep.hη (h.trans (map_zero _).symm))
  exact (P.sys.jump.window.prep.hnz _ (words_mem _ _ _) y hy zero).resolve_left wn

theorem spans [IsAlgClosed K] :
    P.N.map (B0 a η).mkQ = P.pairCode.range ∧ finrank K P.N = 2 := by
  let Q := (B0 a η).mkQ
  have zero : (P.N ⊓ Q.ker : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    exact P.separate ((Submodule.Quotient.mk_eq_zero _).mp hz.2) hz.1.2
  have rank := count_kernel Q P.N
  rw [zero,finrank_bot,add_zero] at rank
  obtain ⟨u,hu⟩ := unit_row P.sys.jump.window.prep
  have sub : P.N.map Q ≤ P.pairCode.range := by
    rintro _ ⟨z,hz,rfl⟩
    have h := P.proj_in z hz.1 u
    rwa [hu,one_mul] at h
  have lo : 2 ≤ finrank K P.N :=
    (show ∀ x y z : ℕ, x+y=z → x≤7 → z=9 → 2≤y by omega) _ _ _
      (count_kernel (mult a η r) P.join.range) P.at_most P.nine
  have eq := Submodule.eq_of_le_of_finrank_le sub (P.space_size.le.trans (lo.trans_eq rank.symm))
  exact ⟨eq,rank.symm.trans ((congrArg (fun R : Submodule K (QuotB a η) => finrank K R) eq).trans P.space_size)⟩

theorem invariant [IsAlgClosed K] (z : I → K) (hz : z ∈ P.N) (u : V K) :
    words a η u * z ∈ P.N := by
  obtain ⟨x,hx,e⟩ := P.spans.1.ge (P.proj_in z hz.1 u)
  have base : words a η u * z - x ∈ B0 a η := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (B0 a η).mkQ (words a η u * z - x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr e.symm
  have zero : words a η r * (words a η u * z - x) = 0 := by
    rw [mul_sub,mul_left_comm,show words a η r * z = 0 from hz.2,show words a η r * x = 0 from hx.2,
      mul_zero,sub_zero]
  rwa [sub_eq_zero.mp (P.separate base zero)]

end Coupled

end
end Length39.Four
