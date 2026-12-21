module

public import Endpoint

@[expose] public section

/-!
Evaluation of the projected physical contractions on one row is onto
the full matrix space. The other constraints give two independent
generators that remain visible outside the separable part.
-/
namespace Rank38
open Matrix Module MMRank Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev PhysMap (K : Type*) [Field K] := Test K →ₗ[K] V K

def onRow (u : P3 K) : PhysMap K →ₗ[K] M4 K where
  toFun Q := LinearMap.toMatrix' (Q.comp ((vecMulVecBilin K K).flip u))
  map_add' := by intros; rw [LinearMap.add_comp,map_add]
  map_smul' := by intros; rw [LinearMap.smul_comp,map_smul,RingHom.id_apply]

omit [Fintype I] in
theorem onRow_apply (u : P3 K) (Q : PhysMap K) (x : V K) :
    onRow u Q *ᵥ x = Q (vecMulVec x u) := by
  change LinearMap.toMatrix' (Q.comp ((vecMulVecBilin K K).flip u)) *ᵥ x = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

omit [Fintype I] in
theorem matrix_ext {U W : M4 K} (h : ∀ x, U *ᵥ x = W *ᵥ x) : U = W := by
  classical
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i

omit [Fintype I] in
theorem sep_row (u : P3 K) (θ : V K) (X : Chart K) :
    onRow u (separableMap matrixTracePairing θ X) = vecMulVec θ (u ᵥ* X) := by
  apply matrix_ext
  intro x
  rw [onRow_apply,vecMulVec_mulVec,op_smul_eq_smul]
  funext i
  rw [separableMap_apply,matrixTracePairing_apply,vecMulVec_mul,trace_vecMulVec]
  simp only [Pi.smul_apply,smul_eq_mul,dotProduct_comm x]

theorem contraction_row (u : P3 K) (i : I) :
    onRow u (contraction a η J i) = word a η J u i • a.V i := by
  apply matrix_ext
  intro x
  rw [onRow_apply,contraction_eq,vecMulVec_mulVec,op_smul_eq_smul,mulVec_smul,
    smul_mulVec,value,evaluatedAt,dotProduct_mulVec u J]

theorem member (i : I) : contraction a η J i ∈ restricted a η J :=
  ⟨a.toCoefficients.physicalContraction η i,
    Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩,rfl⟩

theorem onto_row (R : Test K) (fr : Frame a η J R) (u : P3 K) (hu : u ≠ 0) :
    (restricted a η J).map (onRow u) = ⊤ := by
  by_contra hn
  obtain ⟨B,hB,ann⟩ := exists_nonzero_trace_annihilator _ hn
  have into : B ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one u hu
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨s,rfl⟩
    have h := ann _ (Submodule.mem_map_of_mem (all_separated a η J R fr.hR (vecMulVec x s)))
    rw [sep_row,vecMul_vecMulVec,dotProduct_comm u x,hx,one_smul,vecMulVec_mul,
      trace_vecMulVec] at h
    change η ⬝ᵥ (s ᵥ* B) = 0
    simpa only [dotProduct_comm (s ᵥ* B) η] using h
  have hz : word a η J u * a.toCoefficients.beta B = 0 := by
    funext i
    have h := ann _ (Submodule.mem_map_of_mem (member a η J i))
    rw [contraction_row,Matrix.smul_mul,trace_smul,smul_eq_mul] at h
    exact h
  have hm : word a η J u ∈ M3 a η J := ⟨u,rfl⟩
  rcases fr.hnz _ (M_sub a η J hm) _ ⟨B,into,rfl⟩ hz with h|h
  · exact hu (word_injective a η J fr.hη (rows_inj J R fr.hR) (h.trans (map_zero _).symm))
  · exact hB (a.beta_injective (h.trans (map_zero _).symm))

def perpendicular (H : Submodule K (Chart K)) :=
  (matrixTracePairing.comp H.subtype).flip.ker

def negligible (θ : V K) (H : Submodule K (Chart K)) : Submodule K (PhysMap K) :=
  ⨅ x : perpendicular H, (Submodule.span K {θ}).comap (LinearMap.applyₗ x.val)

omit [Fintype I] in
theorem negligible_iff (θ : V K) (H : Submodule K (Chart K)) (Q : PhysMap K) :
    Q ∈ negligible θ H ↔ ∀ x ∈ perpendicular H, Q x ∈ Submodule.span K {θ} := by
  rw [negligible,Submodule.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.property⟩

private theorem count_outside {a b c d : ℕ} (h : a+b=c+d) (ha : a ≤ 12)
    (hb : b < 3) (hc : 7 ≤ c) (hd : 8 ≤ d) : False := by omega

theorem outside_one (H : Submodule K (Chart K)) (hd : finrank K H ≤ 5)
    (small : finrank K (lineKernel η (restricted a η J)) < 3)
    (Q : PhysMap K) :
    ∃ i, contraction a η J i ∉ negligible η H ⊔ Submodule.span K {Q} := by
  by_contra! all
  have sub : restricted a η J ≤ negligible η H ⊔ Submodule.span K {Q} := by
    rw [← tests_range,tests,Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact all i
  have ker : perpendicular H ⊓ Q.ker ≤ lineKernel η (restricted a η J) := by
    rintro x ⟨hx,h0⟩
    apply (lineKernel_iff _ _ _).mpr
    intro P hp
    obtain ⟨T,hT,R,hR,rfl⟩ := Submodule.mem_sup.mp (sub hp)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hR
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.mem_ker.mp h0,smul_zero,add_zero]
    exact (negligible_iff _ _ _).mp hT x hx
  let g := (matrixTracePairing.comp H.subtype).flip
  have hg := g.finrank_range_add_finrank_ker
  have hg' := g.range.finrank_le
  rw [Module.finrank_linearMap,finrank_self,mul_one] at hg'
  have hX : finrank K (Test K) = 12 := by simp [Test,Module.finrank_matrix]
  have hdim : 7 ≤ finrank K (perpendicular H) := by
    change 7 ≤ finrank K g.ker
    rw [hX] at hg
    omega
  have q := Q.finrank_range_add_finrank_ker
  have q' := Q.range.finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at q'
  rw [hX] at q
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (perpendicular H) Q.ker
  have cap := (perpendicular H ⊔ Q.ker).finrank_le
  rw [hX] at cap
  have low := Submodule.finrank_mono ker
  have high : 8 ≤ finrank K Q.ker := by omega
  exact count_outside sum cap (low.trans_lt small) hdim high

theorem outside_pair (H : Submodule K (Chart K)) (hd : finrank K H ≤ 5)
    (small : finrank K (lineKernel η (restricted a η J)) < 3) :
    ∃ i j, ∀ c d : K, c • contraction a η J i + d • contraction a η J j ∈ negligible η H →
      c = 0 ∧ d = 0 := by
  obtain ⟨i,hi⟩ := outside_one a η J H hd small 0
  obtain ⟨j,hj⟩ := outside_one a η J H hd small (contraction a η J i)
  refine ⟨i,j,?_⟩
  intro c d h
  have h0 : d = 0 := by
    by_contra hn
    apply hj
    apply (Submodule.smul_mem_iff _ hn).mp
    refine Submodule.mem_sup.mpr ⟨_,h,-(c • contraction a η J i),
      Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))),?_⟩
    abel
  rw [h0,zero_smul,add_zero] at h
  refine ⟨?_,h0⟩
  by_contra hn
  exact hi (Submodule.mem_sup_left ((Submodule.smul_mem_iff _ hn).mp h))

end
end Rank38
