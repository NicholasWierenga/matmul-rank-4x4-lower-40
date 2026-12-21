module

public import Pencil
public import SmallPencils

@[expose] public section

/-! The exact bilinear rank of four by four matrix multiplication is at
least 36 over every field. The conclusion allows arbitrary linear forms
on the inputs, arbitrary outputs, and redundant or zero terms. -/
namespace Projection44
open MMRank Matrix Module Rank344

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem full_bound (hη : η ≠ 0) (h1 : (1 : I → K) ∈ Rank344.M a η)
    (hlen : Fintype.card I = 35) : finrank K (Rank344.D a η) ≤ 6 := by
  have he := a.saturated_physical_length_bound η hη
  rw [Fintype.card_fin,hlen] at he
  have hle := (finrank_conductor_saturated_pair (Rank344.M a η)
    a.toCoefficients.gamma.range h1).1
  change 4 * 4 + (4-1)*finrank K (Rank344.E a η) ≤ 35 at he
  change finrank K (Rank344.D a η) ≤ finrank K (Rank344.E a η) at hle
  omega

theorem tight_cases [IsAlgClosed K] (hη : η ≠ 0)
    (hJ : Function.Injective J.vecMulLinear) (h1 : (1 : I → K) ∈ M3 a η J)
    (hnz : ∀ x ∈ Rank344.M a η, ∀ y ∈ B0 a η, x * y = 0 → x = 0 ∨ y = 0)
    (hz : 7 ≤ finrank K (Z3 a η J)) :
    finrank K (projected a η J) ≤ 4 ∧
    (8 ≤ finrank K (Z3 a η J) → finrank K (pencil a η J).range ≤ 2) ∧
    (9 ≤ finrank K (Z3 a η J) → finrank K (pencil a η J).range ≤ 1) := by
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have hd := hyper_dim η hη
    omega
  have nz := family_nz a η J hη hJ h1 hnz
  have cap := capacity (family a η J) nz hs hf hz
  have hj : H a η J ≤ jointSymmetrizer (family a η J) := joint a η J hη
  have hb := large_z_bound hu hs cap hj
  refine ⟨(dim_H a η J).ge.trans hb,?_,?_⟩
  · intro h8
    by_cases nn : ∀ C ∈ H a η J, ∀ u, u ≠ 0 → C u = 0 → C = 0
    · exact (pencil_no_singular hu hs _ _ (pencil_into a η J) (pencil_sym a η J hη) nn).trans
        (by decide)
    push Not at nn
    obtain ⟨X,hX,u,hu0,hXu,hx⟩ := nn
    have hr := (singular_line cap (hj hX) hx hu0 hXu).2
    have line := one_singular_line hu (family a η J) cap
      (no_fixed_line a η J hη hJ h1 hnz h8) _ hj X hX hr
    exact pencil_one_line hu _ hb X hx hX hr line _ (pencil_into a η J) (pencil_sym a η J hη)
  · intro h9
    exact pencil_no_singular hu hs _ _ (pencil_into a η J) (pencil_sym a η J hη)
      (fun _ hc _ h0 => no_singular (family a η J) nz hu hs hf h9 (hj hc) h0)

theorem exclude35 [IsAlgClosed K] (hlen : Fintype.card I = 35)
    (core : ExactAlgorithm.NormalizedHyperplaneCore a) : False := by
  obtain ⟨θ,hθ,hF,hgen⟩ := core.generic_column
  have hfull := core.one_mem
  have nz := core.restricted_nz
  rw [hF] at hfull nz
  obtain ⟨A,R,hR,h1,hg⟩ := exists_generic a θ hθ hfull
  have hA := rows_inj A R hR
  obtain ⟨sum,hz⟩ := budget a θ A hθ hA h1 nz
  have hd : 4 ≤ finrank K (D3 a θ A) := by omega
  have hgrowth := growth a θ A hθ hgen hA hg h1 (by omega) (by omega)
  have hquot := quotient_bound a θ A R hR
  have he := extra_bound a θ A hθ R hR
  have hf := full_bound a θ hθ hfull hlen
  have h7 : 7 ≤ finrank K (Z3 a θ A) := by omega
  have hp := pencil_bound a θ A hθ hgen R hR hg h1 (by omega)
  obtain ⟨hb,h8,h9⟩ := tight_cases a θ A hθ hA h1 nz h7
  have hz8 : 8 ≤ finrank K (Z3 a θ A) := by omega
  have hy := h8 hz8
  have hz9 : 9 ≤ finrank K (Z3 a θ A) := by omega
  have hy' := h9 hz9
  omega

include a in
theorem lower444 : 36 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 35
    (fun b h => exclude35 b (Fintype.card_fin 35) h)

theorem square_length_ge_36
    (left right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 4) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    36 ≤ Fintype.card I := by
  obtain ⟨b⟩ := Rank344.from_linear_forms left right out h
  exact lower444 b

end Projection44

#print axioms Projection44.square_length_ge_36
