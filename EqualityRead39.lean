module

public import Reduction39

@[expose] public section

/-! At most one common first-column direction can be supported
on the zero set of a projected row. Equality in the dual evaluation
bound would force all omitted labels into the combined readings. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open scoped Classical
variable {b : V K}

section
variable (a : Square K I) (η : V K) (J : Chart K)
theorem core_bound [Infinite K] (R : Test K) (fr : Frame a η J R)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39)
    (G : Set I) (x : I → K) (hx : x ∈ M3 a η J) (xn : x ≠ 0)
    (hz : ∀ i ∈ G, x i = 0) :
    finrank K (groupCore a G) ≤ 1 := by
  classical
  obtain ⟨u,rfl⟩ := hx
  have hu : u ≠ 0 := fun h => xn (by rw [h,map_zero])
  obtain ⟨_,cap⟩ := small_span a η J (rows_inj J R fr.hR) fr.hg G u hu hz
  have sub := core_le a η fr.hη G
  have small : finrank K (groupCore a G) ≤ 1 := by
    by_contra! high
    have dim := Submodule.finrank_mono sub
    have e := Submodule.eq_of_le_of_finrank_le sub (by omega)
    have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) (groupCore a G) := by
      intro i hi
      apply (mem_matricesInto _ _).mpr
      rintro _ ⟨y,rfl⟩
      rw [vecMulLinear_apply,vecMul_transpose]
      have hp : pts a η i ∈ groupCore a G := e.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
      exact fr.hgen G i hi hp y
    have dg : finrank K (groupCore a G) = 2 := by omega
    have bound := Length39.plane_count a hn hr.le G (groupCore a G) dg cols
    have width := finrank_span_le_card (R:=K) (a.U '' G)
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at width
    have hi := width.trans ((Set.ncard_image_le (s:=G) (f:=a.U)).trans bound)
    have le := Submodule.finrank_mono
      (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) (groupCore a G) le_rfl)
    rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at le
    omega
  exact small


end
theorem evaluation_three [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (un : u ≠ 0) (bn : b ≠ 0) :
    3 ≤ finrank K (evaluatedDual a η (u ᵥ* J) b) := by
  let G := {i | words a η (u ᵥ* J) i = 0}
  have sub : coordinateOrthogonal (evaluatedDual a η (u ᵥ* J) b) ≤ groupCore a G := by
    intro p hp
    exact simple_in_core a G p b bn ((Coefficients.mem_supportedTests _ _ _).mp (supported_at p hp))
  have nz : word a η J u ≠ 0 := fun h => un (word_injective _ _ _ rd.core.hη
    (rows_inj _ _ rd.core.hR) (h.trans (map_zero _).symm))
  have small := core_bound a η J R rd.core rd.nonzero hr G (word a η J u)
    ⟨_,rfl⟩ nz (fun _ h => h)
  have hi := (Submodule.finrank_mono sub).trans small
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact (show ∀ k : ℕ, 4-k ≤ 1 → 3 ≤ k by omega) _ hi


theorem equality_control [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (lim : finrank K (dualTest a η).range ≤ 26)
    (d : finrank K (planeValues a η) = 5)
    (un : u ≠ 0) (bn : b ≠ 0) (kill : response a η (u ᵥ* J) b = 0)
    (cap : finrank K (response a η (u ᵥ* J)).ker ≤ 1) :
    finrank K (evaluatedDual a η (u ᵥ* J) b) = 3 ∧
    ∀ i, words a η (u ᵥ* J) i = 0 → dualTest a η (Pi.single i 1) ∈ combined a η := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  obtain ⟨dim,sub⟩ := tight (K:=K) (X:=Double K) (Z:=V K) (readAt (u ᵥ* J) b)
    (combined a η) (dualTest a η).range (combined_sub rd.core.hη)
    (combined_size d _ cap) lim (combined_row vn kill)
    (evaluation_three rd hr un bn)
  refine ⟨dim,fun i hi => sub ⟨⟨_,rfl⟩,?_⟩⟩
  change readAt (u ᵥ* J) b (dualTest a η (Pi.single i 1)) = 0
  rw [atom,hi,zero_smul]


end
end Length39
