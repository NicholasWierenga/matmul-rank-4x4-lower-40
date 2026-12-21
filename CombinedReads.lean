module

public import Controlled
public import NoDiagonalCut
public import ThreeMeasurements

@[expose] public section

/-! A generator in the combined space belongs to the readings
alone. Its full matrix factors through the same five-space. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

open scoped Classical

def Reads (a : Square K I) (η : V K) (i : I) : Prop :=
  ∃ T : planeValues a η →ₗ[K] V K, ∀ v x, T (normalizedRead a η v x) = words a η v i • (x ᵥ* a.W i)

theorem unit_row (prep : Prepared a η) : ∃ p, words a η p = 1 := by
  obtain ⟨B,hB,hb⟩ := prep.h1
  obtain ⟨p,hp⟩ := hyperplaneInput_surjective η prep.hη ⟨B,hB⟩
  exact ⟨p,(congrArg a.toCoefficients.alpha (congrArg Subtype.val hp)).trans hb⟩

theorem cut_size (prep : Prepared a η) (i : I) : finrank K (cutRows a η i) = 3 := by
  obtain ⟨p,hp⟩ := unit_row prep
  let L := (LinearMap.proj i).comp (words a η)
  have onto : Function.Surjective L := by
    intro z
    refine ⟨z • p,?_⟩
    change words a η (z • p) i = z
    rw [map_smul,hp,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  have d := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,
    show finrank K (V K) = 4 by simp [V]] at d
  change finrank K L.ker = 3
  omega

theorem combined_reads [IsAlgClosed K] (prep : Prepared a η)
    (many : 7 ≤ finrank K (fullZ a η)) (d : finrank K (planeValues a η) = 5)
    (i : I) (hi : dualTest a η (Pi.single i 1) ∈ combined a η) : Reads a η i := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,e⟩ := Submodule.mem_sup.mp hi
  have val (v x : V K) :
      R (normalizedRead a η v x) + (s ⬝ᵥ x) • v = words a η v i • (x ᵥ* a.W i) := by
    have eq := congrArg (readAt v x) e
    rw [map_add,atom] at eq
    exact eq
  have cap (v : V K) (vn : v ≠ 0) : finrank K (normalizedRead a η v).ker ≤ 1 := by
    rw [normal_kernel]
    exact cap_ker prep many _ vn
  have zero : s = 0 := by
    refine no_diagonal_cut (K:=K) (Y:=planeValues a η) d (normalizedRead a η) cap (-R)
      (cutRows a η i) (cut_size prep i) s ?_
    intro v hv x
    have h := val v x
    rw [show words a η v i = 0 from hv,zero_smul] at h
    exact (eq_neg_of_add_eq_zero_right h).symm
  exact ⟨R,fun v x => by simpa only [zero,zero_dotProduct,zero_smul,add_zero] using val v x⟩

end
end High39
