module

public import FixedRows40

@[expose] public section

/-! In the small product regime, failure of the strict first-conductor
gap fixes the image of every row evaluation at once. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {n : ℕ}

def chartEval (a : Square K I) (η : V K) (J : Chart K) :
    P3 K →ₗ[K] projected a η J →ₗ[K] V K where
  toFun u := evalH a η J u
  map_add' := by intros; unfold evalH rowEval;rw [map_add];rfl
  map_smul' := by intros; unfold evalH rowEval;rw [map_smul];rfl

theorem pencil_spans (a : Square K I) (η : V K) (J : Chart K)
    (L : Submodule K (V K)) (all : ∀ d u v, pencil a η J d u v ∈ L) :
    ∀ v, (chartEval a η J v).range ≤ L := by
  rintro v _ ⟨⟨C,hc⟩,rfl⟩
  change v ᵥ* C ∈ L
  obtain ⟨X,hX,rfl⟩ := hc
  change v ᵥ* (J*X) ∈ L
  rw [span_first] at hX
  induction hX using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨⟨d,u⟩,rfl⟩ := h
    have h := all d u v
    change rowLinearEquiv (J * first a η J d u) v ∈ L at h
    rwa [rowLinearEquiv_apply, Matrix.vecMulLinear_apply] at h
  | zero => rw [Matrix.mul_zero,vecMul_zero];exact L.zero_mem
  | add X Y _ _ hx hy => rw [Matrix.mul_add,vecMul_add];exact L.add_mem hx hy
  | smul r X _ hx => rw [Matrix.mul_smul,vecMul_smul];exact L.smul_mem r hx

theorem Good.fixed_row_space [CharZero K] [IsAlgClosed K]
    (G : Good a η J R f n) (rect : RectBound K 3 33) (loss : no_plane a η J)
    (hn : n ≤ 2) (low : finrank K (M3 a η J * B0 a η) ≤ 20)
    (gap : finrank K (projected a η J) ≤ finrank K (D3 a η J))
    (dmax : finrank K (D3 a η J) ≤ 5) :
    ∃ S : Submodule K (V K), finrank K S + 2 = finrank K (projected a η J) ∧
      ∀ C ∈ projected a η J, ∀ v, v ᵥ* C ∈ S := by
  have fr := G.rd.core
  obtain ⟨dz,_,db,_⟩ := G.first_range rect hn
  let p := finrank K (projected a η J) - 2
  have dim (u : P3 K) (un : u ≠ 0) : finrank K (chartEval a η J u).range = p := by
    have upper := chart_upper a η J fr.hη
    have bound := Rank38.row_cap a η J R fr u un
    have high : 2 ≤ finrank K (evalH a η J u).ker := by
      by_contra! small
      exact gap.not_gt (rank_gap a η J fr.hη loss fr.h1 (by omega) _ un (by omega))
    have h := (evalH a η J u).finrank_range_add_finrank_ker
    change finrank K (evalH a η J u).range = _
    have s : finrank K (evalH a η J u).ker = 2 := by omega
    rw [s] at h
    exact (Nat.eq_sub_of_add_eq h)
  have sym (d : D3 a η J) (u v : P3 K) : pencil a η J d u v = pencil a η J d v u :=
    pencil_sym a η J fr.hη _ ⟨d,rfl⟩ u v
  have inj := pencil_faithful rect G.rd G.size (G.dim.le.trans (by omega))
  have free (d : D3 a η J) (kill : ∀ u v, pencil a η J d u v = 0) : d = 0 := by
    apply inj
    rw [map_zero]
    exact LinearMap.ext fun u => LinearMap.ext (kill u)
  have d : 4 ≤ finrank K (D3 a η J) := by omega
  obtain ⟨S,ds,le⟩ := fixed_rows (chartEval a η J) (pencil a η J) (Y a η J) sym
    (fun d u v => by
      change v ᵥ* (J * first a η J d u) = rowLinearEquiv (J * first a η J d u) v
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]) p (by unfold p; omega) dim d free (pencil_spans a η J) (by unfold p; omega)
  obtain ⟨u,un⟩ := exists_ne (0 : P3 K)
  have size := (dim u un).ge.trans (Submodule.finrank_mono (le u))
  refine ⟨S,?_,fun C hc v => le v ⟨⟨C,hc⟩,rfl⟩⟩
  unfold p at size ds
  omega

end
end Length39.Small

#print axioms Length39.Small.Good.fixed_row_space

