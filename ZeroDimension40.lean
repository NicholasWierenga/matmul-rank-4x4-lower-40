module

public import KernelLift40

@[expose] public section

/-! In a maximal chart, six dimensions in the full physical space require at least 21 projected product dimensions. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem full_lower (hη : η ≠ 0) (hreg : regular a η)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0) :
    61 + 8 * finrank K (Rank344.E a η) ≤ 3 * finrank K (Full.space a η) := by
  let S := a.toCoefficients.physicalContractionSpan η Set.univ
  have mem (i : I) : contraction a η (1 : M4 K) i ∈ S := by
    have eq : contraction a η (1 : M4 K) i = a.toCoefficients.physicalContraction η i := by
      apply LinearMap.ext
      intro T
      change a.toCoefficients.physicalContraction η i (T*1) = _
      rw [Matrix.mul_one]
    rw [eq]
    exact Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩
  have small := line_kernel_small a η 1 hη hreg 1 (Matrix.one_mul _) hnz S mem
  rw [Fintype.card_fin] at small
  have dim : finrank K (M4 K) = 4*4 := by simp [M4,Module.finrank_matrix]
  have bound := strict_dimension 4 dim dim
    (matrixTracePairing (K := K) (P := Fin 4) (S := Fin 4))
    matrixTracePairing_injective (Rank344.Phys a η) S η hη
    (a.trace_separable_mem_physicalContractionSpan η)
    (a.conductorPhysicalSpace_separable_mem η hη Set.univ (by intros; trivial)) small
  rw [Rank344.dim_phys] at bound
  exact bound


variable {a η J} {R : Test K} {f : V K} {n : ℕ}

theorem MaxChart.rescale (mx : MaxChart a η J) (c : I → Kˣ) :
    MaxChart (a.rescale c) η J := by
  let n (B : Chart K) (W : Submodule K (Full.PhysMap K)) :=
    finrank K ((restrictMap B).domRestrict W).ker
  intro B
  change n J (Full.space (a.rescale c) η) ≤ n B (Full.space (a.rescale c) η)
  rw [space_rescale a η c]
  exact mx B

set_option maxHeartbeats 800000 in
theorem chart_size (a : Square K I) (η : V K) (J : Chart K) :
    finrank K (restricted a η J) + finrank K (chartMap a η J).ker =
        finrank K (Full.space a η) := by
  let _ : AddCommGroup (Full.space a η) := Submodule.addCommGroup (R:=K) (M:=Full.PhysMap K) _
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(Full.space a η))
    (V₂:=Rank38.PhysMap K) (chartMap a η J)
  rw [chart_range] at h
  exact h

namespace Good
variable [IsAlgClosed K] (G : Good a η J R f n)
include G

theorem full_six (mx : MaxChart a η J) (thin : Thin a η) (fn : f ≠ 0)
    (hi : 6 ≤ finrank K (Rank344.E a η)) : 21 ≤ finrank K (M3 a η J * B0 a η) := by
  by_contra! small
  have fr := G.rd.core
  have lo := G.star_bound (by omega)
  have six : finrank K (starImage a η J) = 6 := (G.star_dim (by omega)).trans (by omega)
  have cap := chart_upper a η J fr.hη
  have lim := kernel_four fr G.rd.hf fn mx thin _ six (star_directions fr.hη) (by omega)
  have size := chart_size a η J
  have need := full_lower a η fr.hη fr.hreg fr.hnz
  omega

theorem five_cost (loss : no_plane a η J) (hd : 5 ≤ finrank K (D3 a η J)) :
    20 ≤ finrank K (M3 a η J * B0 a η) := by
  by_contra! low
  have fr := G.rd.core
  have dim := G.row_bound
  obtain ⟨u,un,h⟩ := Rank38.vanish_two a η J R fr (by omega)
  have cap := chart_upper a η J fr.hη
  have := rank_gap a η J fr.hη loss fr.h1 (by omega) u un (by omega)
  omega

theorem at_most_five (rect : RectBound K 3 33) (mx : MaxChart a η J)
    (thin : Thin a η) (fn : f ≠ 0) (loss : no_plane a η J) :
    finrank K (D3 a η J) ≤ 5 := by
  by_contra! big
  have cost := G.five_cost loss (by omega)
  obtain ⟨bound,cap,_,_⟩ := G.at_five rect (by omega)
  have extra := extra_product G.rd.core G.size
  have three : finrank K (Rank344.D a η) = 3 := by omega
  have e := (first_cap rect G.rd G.size).2.2.1 three
  have := G.full_six mx thin fn e
  omega

theorem no_zero (rect : RectBound K 3 33) (mx : MaxChart a η J)
    (thin : Thin a η) (fn : f ≠ 0) (loss : no_plane a η J) : 1 ≤ n := by
  have h := G.at_most_five rect mx thin fn loss
  have b := (projected_budget G.rd.core G.size).1
  rw [G.dim] at b
  omega

end Good
end
end Length39.Small

#print axioms Length39.Small.Good.full_six
#print axioms Length39.Small.Good.no_zero



