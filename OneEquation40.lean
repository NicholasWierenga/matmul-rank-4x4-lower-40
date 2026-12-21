module

public import PairZero40

@[expose] public section

/-! The missing scalar products are the difference of two products
orthogonal to the base. Projection onto three labels preserves
pairing with every second coefficient. -/
namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
variable {u : V K} {K0 : M4 K}
namespace Missing


theorem erased_sum [Infinite K] (A : Narrow a η S) (cl : High39.Last.Class a η G)
    (van : ∀ i ∈ G, words a η u i = 0)
    (outside : ∀ i ∉ G, words a η t i * a.toCoefficients.gamma C i =
      words a η u i * a.toCoefficients.gamma K0 i) :
    ∑ i : G, (words a η t i.val * a.toCoefficients.gamma C i.val) • a.V i.val = 0 := by
  let y := words a η t * a.toCoefficients.gamma C
  have e : coordinateProjection K G y = y - words a η u * a.toCoefficients.gamma K0 := by
    funext i
    by_cases hi : i ∈ G
    · simp [hi,van _ hi]
    simp [hi,y,outside i hi]
  have early : coordinateProjection K G y ∈ coordinateOrthogonal (B0 a η) := by
    rw [e]
    apply Small.full_orth
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (words_mem a η t) ⟨C,rfl⟩)
      (Submodule.mul_mem_mul (words_mem a η u) ⟨K0,rfl⟩)
  have small : G.ncard ≤ 3 := by
    rcases G.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    exact Four.small_class A.rect A.data i hi (fun j hj v => cl i hi j hj _ (words_mem a η v))
  ext r s
  let B : M4 K := Matrix.single s r 1
  have zero := FirstFlags.proj_pair A.data.triples small y early B
  rw [Matrix.sum_apply,Matrix.zero_apply,← zero]
  symm
  apply Finset.sum_congr_set G
  · intro i hi
    have eq : a.toCoefficients.beta B i = a.V i r s := by
      change trace (a.V i * Matrix.single s r 1) = _
      simp [trace,Matrix.mul_apply,Matrix.single_apply,ite_and]
    rw [eq]
    simp [hi,y]
  intro i hi
  simp [hi]

end Missing
end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Missing.erased_sum

namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
variable {u : V K} {K0 : M4 K}
namespace Missing


theorem left_zero (A : Narrow a η S) (cl : High39.Last.Class a η G)
    (ht : p ⬝ᵥ t = 1) (mask : ∀ i ∈ G, ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (non : ¬ ∀ i ∈ G, ∀ j ∈ G, a.U i = a.U j)
    (v : V K) (hv : p ⬝ᵥ v = 0) (k : I) (hk : k ∈ G) :
    v ᵥ* a.U k = 0 := by
  have alt : ∃ j ∈ G, a.U j ≠ a.U k := by
    by_contra! same
    exact non fun i hi j hj => (same i hi).trans (same j hj).symm
  obtain ⟨j,hj,ne⟩ := alt
  have same := cl.columns hj hk
  have prop := A.data.win.prep.hdir j k (by intro x y;rw [same,mul_comm])
  have cols := (common_columns _ _ η _ (pts_nonzero A.data.win.prep k) same rfl ne prop).2
  apply blocked_matrix
  intro y
  have m : a.U k *ᵥ y ∈ Submodule.span K {pts a η k} := by
    rw [← vecMul_transpose]
    exact (mem_matricesInto _ _).mp cols ⟨y,rfl⟩
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp m
  change c • (a.U k *ᵥ η) = _ at e
  rw [← e,MarkerPair.as_axis ht (mask k hk),smul_dotProduct,smul_dotProduct,hv,smul_zero,smul_zero]

theorem mixed {v : V K} (kill : ∀ i ∈ G, v ᵥ* a.U i = 0)
    (outside : ∀ i ∉ G, words a η t i * a.toCoefficients.gamma C i =
      words a η u i * a.toCoefficients.gamma K0 i)
    (z : fullZ a η) : v ᵥ* (C * realize a η z t) = v ᵥ* (K0 * realize a η z u) := by
  rw [a.rotate.exact_formula,a.rotate.exact_formula,Coefficients.evaluate,Coefficients.evaluate,
    vecMul_sum,vecMul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change v ᵥ* ((a.toCoefficients.beta (realize a η z t) i * a.toCoefficients.gamma C i) • a.U i) =
    v ᵥ* ((a.toCoefficients.beta (realize a η z u) i * a.toCoefficients.gamma K0 i) • a.U i)
  rw [vecMul_smul,vecMul_smul]
  by_cases hi : i ∈ G
  · rw [kill i hi,smul_zero,smul_zero]
  rw [beta_realize,beta_realize,Pi.mul_apply,Pi.mul_apply,mul_comm (words a η t i),
    mul_comm (words a η u i),mul_assoc,mul_assoc,outside _ hi]

theorem move {v : V K} (kill : ∀ i ∈ G, v ᵥ* a.U i = 0)
    (outside : ∀ i ∉ G, words a η t i * a.toCoefficients.gamma C i =
      words a η u i * a.toCoefficients.gamma K0 i)
    (F : Maps K) (mem : F ∈ fullMaps a η) :
    v ⬝ᵥ (C *ᵥ F t) = v ⬝ᵥ (K0 *ᵥ F u) := by
  induction mem using Submodule.span_induction with
  | mem F h =>
    obtain ⟨z,hz,b,rfl⟩ := h
    change v ⬝ᵥ (C *ᵥ (realize a η ⟨z,hz⟩ t *ᵥ b)) =
      v ⬝ᵥ (K0 *ᵥ (realize a η ⟨z,hz⟩ u *ᵥ b))
    rw [mulVec_mulVec,mulVec_mulVec,dotProduct_mulVec,dotProduct_mulVec,mixed kill outside]
  | zero => simp
  | add F H _ _ e h =>
    rw [LinearMap.add_apply,LinearMap.add_apply,mulVec_add,mulVec_add,dotProduct_add,dotProduct_add,e,h]
  | smul c F _ h =>
    rw [LinearMap.smul_apply,LinearMap.smul_apply,mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,h]

end Missing
end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Missing.move

namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
variable {u : V K} {K0 : M4 K}



theorem equation [Infinite K] (A : Narrow a η S) (p s t : V K) (_pn : p ≠ 0) (_sn : s ≠ 0)
    (ht : p ⬝ᵥ t = 1) (G : Set I) (cl : High39.Last.Class a η G)
    (mask : ∀ i ∈ G, ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (mem : tensor p s ∈ fullMaps a η) (K0 : M4 K) (u : V K) (hu : p ⬝ᵥ u = 0)
    (C : M4 K) (outside : ∀ i ∉ G, words a η t i * a.toCoefficients.gamma C i =
      words a η u i * a.toCoefficients.gamma K0 i) :
    (∑ i : G, (words a η t i.val * a.toCoefficients.gamma C i.val) • a.V i.val = 0) ∧
      ((∀ i ∈ G, ∀ j ∈ G, a.U i = a.U j) ∨ C *ᵥ s ∈ Submodule.span K {p}) := by
  refine ⟨Missing.erased_sum A cl (fun i hi => mask i hi u hu) outside,?_⟩
  apply or_iff_not_imp_left.mpr
  intro non
  by_contra bad
  obtain ⟨v,nz,zero⟩ := separate_row _ _ bad
  have kill := Missing.left_zero A cl ht mask non v (zero p (Submodule.mem_span_singleton_self _))
  have h := Missing.move kill outside _ mem
  change v ⬝ᵥ (C *ᵥ ((p ⬝ᵥ t) • s)) = v ⬝ᵥ (K0 *ᵥ ((p ⬝ᵥ u) • s)) at h
  rw [ht,one_smul,hu,zero_smul,mulVec_zero,dotProduct_zero] at h
  exact nz ((dotProduct_comm _ _).trans h)

end
end Length39.Four.Relations.Global
#print axioms Length39.Four.Relations.Global.equation
