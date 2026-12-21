module

public import QuotientSmall

@[expose] public section

/-! A plane killed by all quotient symmetrizers forces every
single-line test into the projected first space. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank344
variable (η : V K) (J : Chart K) (L : Submodule K (V K))

abbrev reducedG := (jointSymmetrizer (family a η J)).map (moduloLine (P3 K) L)

theorem full_missing (hη : η ≠ 0) (hl : finrank K L = 1)
    (dim : finrank K (reducedG a η J L) ≤ 1)
    (u : P3 K) (onto : Function.Surjective (evalH a η J u)) : False := by
  let T := (LinearMap.applyₗ u).domRestrict (reducedG a η J L)
  have sur : Function.Surjective T := by
    intro x
    obtain ⟨v,rfl⟩ := L.mkQ_surjective x
    obtain ⟨C,rfl⟩ := onto v
    have h : rowLinearEquiv C.val ∈ jointSymmetrizer (family a η J) :=
      joint a η J hη (show rowLinearEquiv C.val ∈ Projection44.H a η J from
        ⟨_,C.property,rfl⟩)
    refine ⟨⟨_,⟨_,h,rfl⟩⟩,?_⟩
    change L.mkQ (rowLinearEquiv C.val u) = _
    rw [rowLinearEquiv_apply]
    rfl
  have lo := T.finrank_range_le
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Submodule.finrank_quotient,
    show finrank K (V K) = 4 by simp [V],hl] at lo
  exact (by decide : ¬(4:ℕ)-1 ≤ 1) (lo.trans dim)

theorem plane_fills [IsAlgClosed K] (hl : finrank K L = 1) (R : Test K)
    (fr : Frame a η J R) (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (hd : 3 ≤ finrank K (D3 a η J))
    (P : Submodule K (P3 K)) (dp : finrank K P = 2)
    (kill : ∀ T ∈ reducedG a η J L, P ≤ T.ker) :
    matricesInto (S:=Fin 3) L ≤ projected a η J := by
  let M := P.map (word a η J)
  have hi := rows_inj _ _ fr.hR
  have hm : finrank K M = 2 := by
    rw [show M = P.map (word a η J) from rfl,← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj (show Function.Injective ((word a η J).domRestrict P)
        from fun _ _ he => Subtype.ext (word_injective a η J fr.hη hi he)),dp]
  have prod : M * D3 a η J ≤ (matricesInto (S:=Fin 4) L).map a.toCoefficients.gamma := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,hp,rfl⟩ y hy
    let d : D3 a η J := ⟨y,hy⟩
    refine ⟨_,(mem_matricesInto L _).mpr ?_,gamma_first a η J d u⟩
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero L).mp
      (kill _ ⟨_,rowLift_mem a η J x d,rfl⟩ hp)
  have cap := Submodule.finrank_map_le a.toCoefficients.gamma (matricesInto (S:=Fin 4) L)
  rw [finrank_matricesInto,hl,Fintype.card_fin] at cap
  have lower := coordinate_product_growth_of_noZeroDivisors M (D3 a η J)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun m hm d hd => projected_nozero38 a η J hn fr.hη fr.hgen hi fr.hg fr.h1 hr.le
      m (by obtain ⟨u,_,rfl⟩ := hm; exact ⟨u,rfl⟩) d hd)
  have eq := Submodule.eq_of_le_of_finrank_le prod (by omega)
  have le : M * D3 a η J ≤ M3 a η J * D3 a η J := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,_,rfl⟩ w hw
    exact Submodule.mul_mem_mul ⟨u,rfl⟩ hw
  intro C hc
  have m : R*C ∈ matricesInto (S:=Fin 4) L := by
    apply (mem_matricesInto L _).mpr
    rintro _ ⟨z,rfl⟩
    rw [vecMulLinear_apply,← vecMul_vecMul]
    exact (mem_matricesInto _ _).mp hc ⟨_,rfl⟩
  refine ⟨R*C,le (eq.ge ⟨_,m,rfl⟩),?_⟩
  change J*(R*C) = C
  rw [← Matrix.mul_assoc,fr.hR,Matrix.one_mul]

theorem plane_small (hη : η ≠ 0) (hl : finrank K L = 1)
    (P : Submodule K (P3 K)) (kill : ∀ T ∈ reducedG a η J L, P ≤ T.ker) :
    ∀ u ∈ P, finrank K (evalH a η J u).range ≤ 1 := by
  intro u hu
  have sub : (evalH a η J u).range ≤ L := by
    rintro _ ⟨C,rfl⟩
    have h : rowLinearEquiv C.val ∈ jointSymmetrizer (family a η J) :=
      joint a η J hη (show rowLinearEquiv C.val ∈ Projection44.H a η J from
        ⟨_,C.property,rfl⟩)
    have z : L.mkQ (rowLinearEquiv C.val u) = 0 := kill _ ⟨_,h,rfl⟩ hu
    rw [rowLinearEquiv_apply] at z
    exact (Submodule.Quotient.mk_eq_zero _).mp z
  exact (Submodule.finrank_mono sub).trans_eq hl

end
end Five39
