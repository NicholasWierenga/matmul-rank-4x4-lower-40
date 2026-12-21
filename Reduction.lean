module

public import CommonLine

@[expose] public section

/-! A length-36 algorithm would have exactly the dimensions below.
No hypothesis about the rank distribution of its terms is required. -/
namespace Projection44
open MMRank Matrix Module Rank344
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem limit_pencil [IsAlgClosed K] (R : Test K) (fr : Frame a η J R)
    (hz : 7 ≤ finrank K (Z3 a η J))
    (free : ∀ L : Submodule K (V K), finrank K L = 1 →
      ¬∀ u, L ≤ blocked (family a η J) u) :
    finrank K (pencil a η J).range ≤ 2 := by
  have hu : finrank K (P3 K) = 3 := by simp [P3]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have hd := hyper_dim η fr.hη
    omega
  have nz := family_nz a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz
  have cap := capacity (family a η J) nz hs hf hz
  have hj : H a η J ≤ jointSymmetrizer (family a η J) := joint a η J fr.hη
  have hb := large_z_bound hu hs cap hj
  by_cases nn : ∀ C ∈ H a η J, ∀ u, u ≠ 0 → C u = 0 → C = 0
  · exact (pencil_no_singular hu hs _ _ (pencil_into a η J) (pencil_sym a η J fr.hη) nn).trans
      (by decide)
  push Not at nn
  obtain ⟨X,hX,u,hu0,hXu,hx⟩ := nn
  have hr := (singular_line cap (hj hX) hx hu0 hXu).2
  have line := one_singular_line hu (family a η J) cap free _ hj X hX hr
  exact pencil_one_line hu _ hb X hx hX hr line _ (pencil_into a η J) (pencil_sym a η J fr.hη)

theorem dimensions [IsAlgClosed K] (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 36) :
    finrank K (Z3 a η J) = 6 ∧ finrank K (D3 a η J) = 6 ∧
    finrank K (projected a η J) = 4 ∧ finrank K (E3 a η J) = 8 := by
  obtain ⟨h6,he⟩ := possibilities a η J fr.hn fr.hη fr.hgen fr.hreg R fr.hR fr.hg fr.h1 fr.hnz hr
  suffices hz : finrank K (Z3 a η J) = 6 from ⟨hz,he hz⟩
  have hinj := pencil_injective a η J fr.hη R fr.hR fr.hs fr.h1 fr.hnz (by omega)
  have hp := LinearMap.finrank_range_of_inj hinj
  have hi := rows_inj J R fr.hR
  obtain ⟨sum,cap⟩ := budget a η J fr.hη hi fr.h1 fr.hnz
  by_contra hne
  have hz : 7 ≤ finrank K (Z3 a η J) := by omega
  obtain ⟨_,h8,h9⟩ := tight_cases a η J fr.hη hi fr.h1 fr.hnz hz
  have hsmall : finrank K (Z3 a η J) < 9 := by
    by_contra! h
    have hh := h9 h
    omega
  have hd : 4 ≤ finrank K (D3 a η J) := by omega
  have free := no_common a η J R fr (by omega) hz hd
  have h2 := limit_pencil a η J R fr hz free
  omega

theorem reduce36 [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 36) :
    ∃ b : Square K I, ∃ θ B R, Frame b θ B R ∧
      finrank K (Z3 b θ B) = 6 ∧ finrank K (D3 b θ B) = 6 ∧
      finrank K (projected b θ B) = 4 ∧ finrank K (E3 b θ B) = 8 := by
  obtain ⟨b,θ,B,R,fr⟩ := frame_exists a hn
  exact ⟨b,θ,B,R,fr,dimensions b θ B R fr hr⟩

end
end Projection44

#print axioms Projection44.reduce36
