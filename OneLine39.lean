module

public import ImageFour39

@[expose] public section

/-! If all blocked labels have the same direction, the readings
force their output coefficients onto one column line. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

local instance valueGroup (a : Square K I) (η : V K) :
    AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem same_small [IsAlgClosed K] (prep : Prepared a η) (hr : Fintype.card I = 39)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i)
    (i : I) (eq : ∀ j, words a η r j = 0 → same a η i j) :
    {j | words a η r j = 0}.ncard ≤ 3 := by
  let Y := planeValues a η
  let _ : AddCommGroup Y := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let H := cutRows a η i
  let Q := normalizedRead a η
  let Z : Submodule K Y := ⨆ s : H, (Q s.val).range
  have low : 4 ≤ finrank K Z := by
    apply image_four (K:=K) (Y:=Y) Q _ H (cut_size prep i) Z
    · intro u hu
      exact le_iSup (fun s : H => (Q s.val).range) ⟨u,hu⟩
    intro u un
    unfold Q
    rw [normal_kernel]
    exact cap_ker prep many u un
  obtain ⟨p,hp⟩ := unit_row prep
  let P := Z.mkQ.comp (Q p)
  let L := coordinateOrthogonal P.ker
  have ls : finrank K L ≤ 1 := by
    have upper : finrank K (Y ⧸ Z) ≤ 1 := by
      rw [Submodule.finrank_quotient]
      change finrank K Y = 5 at d
      omega
    have small := P.range.finrank_le.trans upper
    have size := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=Y ⧸ Z) P
    rw [show finrank K (V K) = 4 by simp [V]] at size
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    exact (show ∀ k j : ℕ, k+j = 4 → k ≤ 1 → 4-j ≤ 1 by omega) _ _ size small
  obtain ⟨E,hE,de⟩ := extend_line L ls
  apply off_line prep hr rn (fun _ h => h) E de
  intro j hj
  obtain ⟨T,hT⟩ := read j hj
  have vanish : Z ≤ T.ker := by
    apply iSup_le
    intro s
    rintro _ ⟨x,rfl⟩
    change T (normalizedRead a η s.val x) = 0
    rw [hT,← eq j hj s.val,show words a η s.val i = 0 from s.property,zero_smul]
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨y,rfl⟩
  apply hE
  intro x hx
  have h : T (normalizedRead a η p x) = 0 :=
    vanish ((Submodule.Quotient.mk_eq_zero Z).mp (LinearMap.mem_ker.mp hx))
  rw [hT,hp,Pi.one_apply,one_smul] at h
  change x ⬝ᵥ (y ᵥ* (a.W j).transpose) = 0
  rw [vecMul_transpose,dotProduct_mulVec,h,zero_dotProduct]

end
end Length39
