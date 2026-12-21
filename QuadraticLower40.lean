module

public import QuadraticUpper40
public import WordDerivation40

@[expose] public section

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three
variable {θ : V K} {c : I → Kˣ} {C : M4 K}

abbrev StrictPair := {x : Fin 4 × Fin 4 // x.1 < x.2}

def asymm (K : Type*) [Field K] : M4 K →ₗ[K] (StrictPair → K) where
  toFun C x := C x.val.1 x.val.2 - C x.val.2 x.val.1
  map_add' := by intro A B; funext x; simp; abel
  map_smul' := by intro t A; funext x; simp [mul_sub]

def form (a : Square K I) (η : V K) : M4 K →ₗ[K] (I → K) where
  toFun C i := pts a η i ⬝ᵥ (C *ᵥ pts a η i)
  map_add' := by intro A B; funext i; simp only [add_mulVec,dotProduct_add,Pi.add_apply]
  map_smul' := by intro t A; funext i; simp [smul_mulVec,dotProduct_smul]

theorem evaluate_form (a : Square K I) (η : V K) (C : M4 K) :
    form a η C = ∑ j : Fin 4, words a η (Pi.single j 1) * words a η (C j) := by
  funext i
  rw [Finset.sum_apply]
  change (pts a η i ⬝ᵥ C *ᵥ pts a η i) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.mul_apply,words_apply,words_apply,single_dotProduct,one_mul]
  rfl

theorem form_range (a : Square K I) (η : V K) :
    (form a η).range ≤ Rank344.M a η * Rank344.M a η := by
  rintro _ ⟨C,rfl⟩
  rw [evaluate_form]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.mul_mem_mul (words_mem _ _ _) (words_mem _ _ _))

theorem singular [IsAlgClosed K]
    (up : finrank K (Rank344.M a η * Rank344.M a η) ≤ 8) :
    ∃ C : M4 K, C ≠ 0 ∧ C.IsSymm ∧ form a η C = 0 ∧ ∃ f : V K, f ≠ 0 ∧ C *ᵥ f = 0 := by
  let H := (form a η).ker ⊓ (asymm K).ker
  have lo : 2 ≤ finrank K H := by
    have h := count_kernel (asymm K) (form a η).ker
    have t := ((form a η).ker.map (asymm K)).finrank_le
    rw [finrank_fintype_fun_eq_card,show Fintype.card StrictPair = 6 by decide] at t
    have r := (form a η).finrank_range_add_finrank_ker
    rw [show finrank K (M4 K) = 16 by simp [M4,finrank_matrix]] at r
    have d := (Submodule.finrank_mono (form_range a η)).trans up
    unfold H
    omega
  let B : H →ₗ[K] V K →ₗ[K] V K := (Matrix.mulVecBilin K K).comp H.subtype
  by_contra none
  have small := finrank_right_le_one_of_nonsingular_bilinear rfl B.flip (by
    intro f D df
    by_cases hf : f = 0
    · exact Or.inl hf
    right
    by_contra dn
    apply none
    refine ⟨D.val,fun e => dn (Subtype.ext e),?_,D.property.1,f,hf,df⟩
    have z (i j : Fin 4) (ij : i < j) : D.val i j = D.val j i :=
      sub_eq_zero.mp (congrFun (show asymm K D.val = 0 from D.property.2) ⟨(i,j),ij⟩)
    ext i j
    rw [transpose_apply]
    rcases lt_trichotomy i j with h|rfl|h
    · exact (z _ _ h).symm
    · rfl
    · exact z _ _ h)
  omega

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three
variable {θ : V K} {c : I → Kˣ} {C : M4 K}

variable [CharZero K]
theorem dot_diff (δ : Derivation ℚ K K) (x y : V K) :
    δ (x ⬝ᵥ y) = x ⬝ᵥ (δ ∘ y) + (δ ∘ x) ⬝ᵥ y := by
  simp only [dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,
    Function.comp_apply]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem matrix_diff (δ : Derivation ℚ K K) (A : M4 K) (x : V K) :
    δ ∘ (A *ᵥ x) = A *ᵥ (δ ∘ x) + Three.tangent δ A *ᵥ x := by
  funext i
  exact dot_diff δ (A i) x

theorem quadratic_diff (δ : Derivation ℚ K K) (x : V K)
    (sym : C.IsSymm) (zero : x ⬝ᵥ C *ᵥ x = 0) :
    (2 : K) * ((δ ∘ x) ⬝ᵥ C *ᵥ x) + (x ⬝ᵥ Three.tangent δ C *ᵥ x) = 0 := by
  have h := dot_diff δ x (C *ᵥ x)
  have vec : x ᵥ* C = C *ᵥ x := by
    simpa only [sym.eq] using vecMul_transpose C x
  rw [zero,map_zero,matrix_diff,dotProduct_add,dotProduct_mulVec x C,vec,
    dotProduct_comm (C *ᵥ x)] at h
  rw [two_mul]
  exact (by abel : _ = ((δ ∘ x) ⬝ᵥ C *ᵥ x + x ⬝ᵥ Three.tangent δ C *ᵥ x) +
    (δ ∘ x) ⬝ᵥ C *ᵥ x).trans h.symm

omit [CharZero K] in
theorem scaled_point (a : Square K I) (c : I → Kˣ) (η : V K) (i : I) :
    pts (a.rescale c) η i = ((c i)⁻¹ : Kˣ).val • pts a η i :=
  smul_mulVec _ _ _

theorem derivative (free : FreeOver (entries a) η) (sym : C.IsSymm)
    (zero : form (a.rescale c) η C = 0) (θ : V K) :
    ∑ j : Fin 4, words (a.rescale c) θ (Pi.single j 1) * words (a.rescale c) η (C j) ∈
      Rank344.M (a.rescale c) η * Rank344.M (a.rescale c) η := by
  obtain ⟨δ,fix,moves⟩ := free θ
  have d (i : I) : δ ∘ pts a η i = pts a θ i := by
    have h (j k : Fin 4) : δ (a.U i j k) = 0 := fix _ (Or.inl ⟨(i,j,k),rfl⟩)
    funext j
    simp [pts,Matrix.mulVec,dotProduct,Derivation.leibniz,h,moves]
  have pre (i : I) : pts a η i ⬝ᵥ C *ᵥ pts a η i = 0 := by
    have h : pts (a.rescale c) η i ⬝ᵥ C *ᵥ pts (a.rescale c) η i = 0 := congrFun zero i
    rw [scaled_point,mulVec_smul,smul_dotProduct,dotProduct_smul] at h
    simpa only [smul_eq_mul,mul_eq_zero,Units.ne_zero,false_or] using h
  let v := ∑ j : Fin 4, words (a.rescale c) θ (Pi.single j 1) * words (a.rescale c) η (C j)
  have eq : (2 : K) • v = -form (a.rescale c) η (Three.tangent δ C) := by
    funext i
    have e : v i = pts (a.rescale c) θ i ⬝ᵥ C *ᵥ pts (a.rescale c) η i := by
      unfold v
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.mul_apply,words_apply,words_apply,single_dotProduct,one_mul]
      rfl
    have diff := quadratic_diff δ _ sym (pre i)
    rw [d] at diff
    change (2 : K) * v i = -(pts (a.rescale c) η i ⬝ᵥ Three.tangent δ C *ᵥ pts (a.rescale c) η i)
    rw [e,scaled_point,scaled_point,mulVec_smul,mulVec_smul,smul_dotProduct,smul_dotProduct,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    rw [← neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left diff)]
    ring
  apply (Submodule.smul_mem_iff _ (show (2 : K) ≠ 0 by norm_num)).mp
  rw [eq]
  exact Submodule.neg_mem _ (form_range _ _ ⟨_,rfl⟩)

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three
variable {θ : V K} {c : I → Kˣ} {C : M4 K}

def differentiated (a : Square K I) (η : V K) (C : M4 K) : Prop :=
  ∀ θ : V K, ∑ j : Fin 4, words a θ (Pi.single j 1) * words a η (C j) ∈
      Rank344.M a η * Rank344.M a η


theorem kill_rows (p : Prepared a η) (diff : differentiated a η C)
    {x : I → K} (hx : x ∈ conductor (quiet a η) (Rank344.M a η))
    (inc : ∀ j, words a η (C j) * x ∈ B0 a η) (j : Fin 4) :
    words a η (C j) * x = 0 := by
  choose B hB using fun k => beta_sub a η (inc k)
  have eq (θ : V K) : ∑ k : Fin 4, vecMulVec (B k *ᵥ θ) (Pi.single k 1) = 0 := by
    have h := Submodule.mul_mem_mul (diff θ) hx
    rw [mul_assoc] at h
    have z : gammaOut a ((∑ k : Fin 4, words a θ (Pi.single k 1) * words a η (C k)) * x) = 0 :=
      silent p ((show Rank344.M a η * (Rank344.M a η * conductor (quiet a η) (Rank344.M a η)) ≤
        Rank344.M a η * quiet a η from Submodule.mul_le.mpr (fun _ hu _ hv =>
        Submodule.mul_mem_mul hu (mul_conductor_le _ _ hv))) h)
    rw [Finset.sum_mul,map_sum] at z
    refine Eq.trans (Finset.sum_congr rfl ?_) z
    intro k _
    rw [mul_assoc,← hB]
    change vecMulVec (B k *ᵥ θ) (Pi.single k 1) = gammaOut a
      (a.toCoefficients.alpha (vecMulVec θ (Pi.single k 1)) * a.toCoefficients.beta (B k))
    rw [gammaOut_mul,mul_vecMulVec]
  have bj : B j = 0 := by
    apply Matrix.mulVec_injective
    funext θ i
    have h := congrArg (fun D : M4 K => D i j) (eq θ)
    simpa [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply] using h
  rw [← hB,bj,map_zero]

theorem word_zero (p : Prepared a η) (diff : differentiated a η C)
    (cn : C ≠ 0) (cf : C *ᵥ f = 0)
    {x : I → K} (hx : x ∈ conductor (quiet a η) (Rank344.M a η))
    (ker : ∀ v, f ⬝ᵥ v = 0 → words a η v * x ∈ B0 a η) (v : V K) (zero : f ⬝ᵥ v = 0) :
    words a η v * x = 0 := by
  obtain ⟨j,jn⟩ : ∃ j, C j ≠ 0 := by
    by_contra! e
    exact cn (Matrix.ext (fun i k => congrFun (e i) k))
  have kill := kill_rows p diff hx (fun k => ker _ ((dotProduct_comm _ _).trans (congrFun cf k))) j
  have wn : words a η (C j) ≠ 0 :=
    fun e => jn (words_injective _ _ p.hη (e.trans (map_zero _).symm))
  exact (p.hnz _ (words_mem _ _ _) _ (ker v zero) (by rw [mul_left_comm,kill,mul_zero])).resolve_left wn

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three
variable {θ : V K} {c : I → Kˣ} {C : M4 K}

def locus (a : Square K I) (η f : V K) : Set I :=
  {i | ∀ u, f ⬝ᵥ u = 0 → words a η u i = 0}


theorem constant (p : Prepared a η) (f : V K) : High39.Last.Class a η (locus a η f) := by
  rintro i hi j hj _ ⟨B,hB,rfl⟩
  obtain ⟨w,hw⟩ := hyperplaneInput_surjective η p.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η w).val = B from congrArg Subtype.val hw]
  change words a η w i = words a η w j
  obtain ⟨e,he⟩ := unit_row p
  have nz : f ⬝ᵥ e ≠ 0 := by
    intro h
    have bad := hi e h
    rw [he] at bad
    exact one_ne_zero bad
  let t := (f ⬝ᵥ w) / (f ⬝ᵥ e)
  have z : f ⬝ᵥ (w - t • e) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have h := hi _ z
  have k := hj _ z
  simp only [map_sub,map_smul,he,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at h k
  exact (sub_eq_zero.mp h).trans (sub_eq_zero.mp k).symm

theorem few [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (f : V K) :
    finrank K (coordinateSection K (quiet a η) (locus a η f)) ≤ 2 := by
  let E := coordinateSection K (quiet a η) (locus a η f)
  by_cases z : E = ⊥
  · change finrank K E ≤ 2
    rw [z,finrank_bot];decide
  obtain ⟨i,hi⟩ : (locus a η f).Nonempty := by
    obtain ⟨x,hx,nz⟩ := E.ne_bot_iff.mp z
    by_contra blank
    exact nz (funext (fun i => (mem_coordinateSection.mp hx).2 i (fun h => blank ⟨i,h⟩)))
  obtain ⟨pn,col⟩ := ordinary p hr (constant p f) le_rfl z i hi
  have size := line_two a rect p.hn hr.le _ _ (finrank_span_singleton pn) col
  have sub : E ≤ (coordinateProjection K (locus a η f)).range := by
    intro x hx
    refine ⟨x,?_⟩
    funext j
    by_cases hj : j ∈ locus a η f
    · simp [hj]
    simp [hj,(mem_coordinateSection.mp hx).2 j hj]
  exact (Submodule.finrank_mono sub).trans ((projection_size _).trans size)

theorem excluded [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (diff : differentiated a η C)
    (cn : C ≠ 0) (fn : f ≠ 0) (cf : C *ᵥ f = 0)
    (W : Submodule K (QuotB a η)) (dw : finrank K W = 3)
    (lifts : ∀ x y, y ∈ W → tensor x y ∈ (globalDefect a η).range)
    (inQ : extensionBy a η W ≤ quiet a η) : False := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  let E := coordinateSection K (quiet a η) (locus a η f)
  have sub : W ≤ E.map ((globalDefect a η).flip u) := by
    intro y hy
    obtain ⟨x,hx⟩ := lifts f y hy
    have mem : x ∈ conductor (extensionBy a η W) (Rank344.M a η) := by
      apply (extension_iff p _ x).mpr
      intro t
      rw [hx]
      exact W.smul_mem _ hy
    have core : x ∈ conductor (quiet a η) (Rank344.M a η) :=
      mem_conductor.mpr (fun m hm => inQ (mem_conductor.mp mem m hm))
    have ker (v : V K) (hv : f ⬝ᵥ v = 0) : words a η v * x ∈ B0 a η := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change globalDefect a η x v = 0
      rw [hx]
      change (f ⬝ᵥ v) • y = 0
      rw [hv,zero_smul]
    refine ⟨x,mem_coordinateSection.mpr ⟨conductor_le_of_one_mem _ _ p.h1 core,?_⟩,?_⟩
    · intro i hi
      by_contra ne
      apply hi
      intro v hv
      exact (mul_eq_zero.mp (show words a η v i * x i = 0 from
        congrFun (word_zero p diff cn cf core ker v hv) i)).resolve_right ne
    change globalDefect a η x u = y
    rw [hx]
    change (f ⬝ᵥ u) • y = y
    rw [dotProduct_comm,hu,one_smul]
  have lo := (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ E).trans (few rect p hr f))
  omega

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three
variable {θ : V K} {c : I → Kˣ} {C : M4 K}

theorem no_zero [CharZero K] [IsAlgClosed K]
    (rect : RectBound K 3 33) (free : FreeOver (entries a) η)
    (A : Data (a.rescale c) η S 3) (gen : Polar.Generic (a.rescale c) η)
    (dense : Three.DenseGood (a.rescale c) η S 3)
    (zero : finrank K (fullZ (a.rescale c) η) = 0) : False := by
  obtain ⟨W,dw,lifts,inQ,big⟩ := fixed_plane rect A zero
  have sub : conductor (extensionBy (a.rescale c) η W) (Rank344.M (a.rescale c) η) ≤
      conductor (quiet (a.rescale c) η) (Rank344.M (a.rescale c) η) := by
    intro x hx
    exact mem_conductor.mpr (fun m hm => inQ (mem_conductor.mp hx m hm))
  have up := square_bound rect A.win.prep A.size A.triples (quiet_cap A rect gen dense)
    (big.trans (Submodule.finrank_mono sub))
  obtain ⟨C,cn,sym,z,f,fn,cf⟩ := singular up
  exact excluded rect A.win.prep A.size (derivative free sym z) cn fn cf W dw lifts inQ

end
end Length39.Null
#print axioms Length39.Null.no_zero
