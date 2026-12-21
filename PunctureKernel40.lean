module

public import VanishFull40
public import Bound334

@[expose] public section

/-! An eight-dimensional space in the three by three matrix space
requires twenty-two products against a free three by four matrix.
Restore one missing elementary matrix with four products. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


abbrev Cell (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Strip (K : Type*) := Matrix (Fin 3) (Fin 4) K

theorem restore (D : Submodule K (Cell K)) (large : 8 ≤ finrank K D) :
    ∃ (i j : Fin 3) (φ : Dual K (Cell K)), ∀ X : Cell K, X - φ X • Matrix.single i j 1 ∈ D := by
  by_cases h : ∀ i j : Fin 3, Matrix.single i j 1 ∈ D
  · refine ⟨0,0,0,?_⟩
    intro X
    rw [LinearMap.zero_apply,zero_smul,sub_zero]
    have e : X = ∑ i, ∑ j, X i j • Matrix.single i j (1:K) := by
      ext i j
      simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
    rw [e]
    exact D.sum_mem fun i _ => D.sum_mem fun j _ => D.smul_mem _ (h _ _)
  push Not at h
  obtain ⟨i,j,bad⟩ := h
  let C : Cell K := Matrix.single i j 1
  let Q := D.mkQ
  have nz : Q C ≠ 0 := fun e => bad ((Submodule.Quotient.mk_eq_zero D).mp e)
  let F := (LinearMap.id (M:=K) (R:=K)).smulRight (Q C)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u e
    exact (smul_eq_zero.mp (show u • Q C = 0 from e)).resolve_right nz
  have top : Submodule.span K {Q C} = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_span_singleton nz,Submodule.finrank_quotient]
    rw [show finrank K (Cell K) = 9 by simp [Cell,Module.finrank_matrix]]
    omega
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨i,j,g.comp Q,?_⟩
  intro X
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp
    (show Q X ∈ Submodule.span K {Q C} by rw [top];trivial)
  have e : g (Q X) = k := by rw [← hk];exact DFunLike.congr_fun hg _
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change Q (X - (g.comp Q) X • C) = 0
  rw [LinearMap.comp_apply,e,map_sub,map_smul,hk,sub_self]

theorem repair (i j : Fin 3) (t : K) (B : Strip K) :
    ∑ k, (t * B j k) • (Matrix.single i k 1 : Strip K) =
      t • (Matrix.single i j (1:K) * B) := by
  ext r l
  by_cases e : i = r
  · subst r
    simp [Matrix.sum_apply,Matrix.single_apply,Matrix.mul_apply]
  simp [Matrix.sum_apply,Matrix.mul_apply,e]

theorem expense (D : Submodule K (Cell K)) (large : 8 ≤ finrank K D)
    (l : I → Dual K (Cell K)) (r : I → Dual K (Strip K)) (out : I → Strip K)
    (prod : ∀ X ∈ D, ∀ B : Strip K, X * B = ∑ i, (l i X * r i B) • out i) :
    22 ≤ Fintype.card I := by
  obtain ⟨i,j,φ,good⟩ := restore D large
  let T := LinearMap.id - φ.smulRight (Matrix.single i j (1:K))
  let left : (I ⊕ Fin 4) → Dual K (Cell K) := Sum.elim (fun k => (l k).comp T) (fun _ => φ)
  let right : (I ⊕ Fin 4) → Dual K (Strip K) := Sum.elim r (fun k => Matrix.entryLinearMap K K j k)
  let sums : (I ⊕ Fin 4) → Strip K := Sum.elim out (fun k => Matrix.single i k 1)
  have formula (X : Cell K) (B : Strip K) :
      X * B = ∑ k, (left k X * right k B) • sums k := by
    rw [Fintype.sum_sum_type]
    change X * B = (∑ k, (l k (T X) * r k B) • out k) +
      (∑ k, (φ X * B j k) • (Matrix.single i k 1 : Strip K))
    rw [← prod (T X) (good X),repair]
    change X * B = (X - φ X • Matrix.single i j (1:K)) * B + _
    rw [Matrix.sub_mul,Matrix.smul_mul,sub_add_cancel]
  have h := Rank334.rectangular_length_ge_26 left right sums formula
  rw [Fintype.card_sum,Fintype.card_fin] at h
  omega

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.expense

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


theorem coordinate (L : Submodule K (V K)) (dim : finrank K L = 3) :
    ∃ (U : Test K) (R : Chart K), R * U = 1 ∧
      ∀ C : M4 K, C.transpose ∈ matricesInto (S:=Fin 4) L → U * R * C = C := by
  let e := LinearEquiv.ofFinrankEq (R:=K) (P3 K) L (by simp [P3,dim])
  let t := L.subtype.comp e.toLinearMap
  obtain ⟨r,hr⟩ := t.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (L.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' t,LinearMap.toMatrix' r,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hr,LinearMap.toMatrix'_id]
  intro C hC
  apply Matrix.ext_of_mulVec_single
  intro j
  have h : C *ᵥ Pi.single j 1 ∈ L := by
    have q : Pi.single j 1 ᵥ* C.transpose ∈ L :=
      (mem_matricesInto _ _).mp hC ⟨_,rfl⟩
    rwa [vecMul_transpose] at q
  rw [← mulVec_mulVec,← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  have v : t (e.symm ⟨_,h⟩) = C *ᵥ Pi.single j 1 :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have y : r (C *ᵥ Pi.single j 1) = e.symm ⟨_,h⟩ :=
    (congrArg r v.symm).trans (DFunLike.congr_fun hr _)
  rw [y]
  exact v

theorem core_cost (a : Square K I) (G : Set I)
    (L M : Submodule K (V K)) (dl : finrank K L = 3) (dm : finrank K M = 3)
    (T : Submodule K (M4 K)) (big : 8 ≤ finrank K T)
    (columns : ∀ C ∈ T, C.transpose ∈ matricesInto (S:=Fin 4) L)
    (rows : ∀ C ∈ T, C ∈ matricesInto (S:=Fin 4) M)
    (supp : ∀ C ∈ T, ∀ i ∉ G, a.toCoefficients.gamma C i = 0) :
    22 ≤ G.ncard ∧ finrank K T ≤ 9 := by
  obtain ⟨U,R,ru,left⟩ := coordinate L dl
  obtain ⟨V',S',sv,right⟩ := coordinate M dm
  let pack : M4 K →ₗ[K] Cell K :=
    (mulRightLinearMap (Fin 3) K S'.transpose).comp (mulLeftLinearMap (Fin 4) K R)
  let unpack : Cell K →ₗ[K] M4 K :=
    (mulRightLinearMap (Fin 4) K V'.transpose).comp (mulLeftLinearMap (Fin 3) K U)
  have back (C) (hc : C ∈ T) : unpack (pack C) = C := by
    have e := congrArg Matrix.transpose (right C.transpose (by rw [transpose_transpose];exact rows C hc))
    rw [transpose_mul,transpose_transpose,transpose_mul] at e
    change U * (R * C * S'.transpose) * V'.transpose = C
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left C (columns C hc),Matrix.mul_assoc,e]
  let D := T.map pack
  have eq : finrank K D = finrank K T := by
    unfold D
    rw [← LinearMap.range_domRestrict]
    apply LinearMap.finrank_range_of_inj
    intro x y h
    exact Subtype.ext ((back _ x.property).symm.trans ((congrArg unpack h).trans (back _ y.property)))
  refine ⟨?_,?_⟩
  · let r : Strip K →ₗ[K] M4 K := mulLeftLinearMap (Fin 4) K S'.transpose
    let α := fun i : G => (LinearMap.proj i.val).comp (a.toCoefficients.gamma.comp unpack)
    let β := fun i : G => (LinearMap.proj i.val).comp (a.toCoefficients.beta.comp r)
    rw [← Set.fintypeCard_eq_ncard]
    apply expense D (big.trans eq.ge) α β (fun i => R * a.U i)
    rintro _ ⟨C,hC,rfl⟩ B
    have id : V'.transpose * S'.transpose = 1 := by rw [← transpose_mul,sv,transpose_one]
    have e : pack C * B = R * (unpack (pack C) * r B) := by
      change pack C * B = R * (U * pack C * V'.transpose * (S'.transpose * B))
      rw [Matrix.mul_assoc (U * pack C) V'.transpose,← Matrix.mul_assoc V'.transpose,id,
        Matrix.one_mul,← Matrix.mul_assoc R,← Matrix.mul_assoc R,ru,Matrix.one_mul]
    rw [e,a.rotate.exact_formula, Coefficients.evaluate,Matrix.mul_sum]
    apply Finset.sum_congr_set G
    · intro i hi
      rw [Matrix.mul_smul,mul_comm (trace _)]
      rfl
    intro i hi
    change R * ((a.toCoefficients.beta (r B) i * a.toCoefficients.gamma (unpack (pack C)) i)
      • a.U i) = 0
    rw [back C hC,supp C hC i hi,mul_zero,zero_smul,Matrix.mul_zero]
  · rw [← eq]
    exact D.finrank_le.trans (by simp [Cell,Module.finrank_matrix])

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.core_cost

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


theorem budget [Infinite K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (G : Set I) (L : Submodule K (V K))
    (dl : finrank K L = 3)
    (h : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) L) :
    finrank K (a.toCoefficients.supportedTests G) ≤ 7 := by
  by_contra! big
  obtain ⟨c,core,η,hη,hF,_⟩ := a.exists_normalized_hyperplane_with_columns hn (by decide)
  let b := a.rescale c
  let T := b.toCoefficients.supportedTests G
  let M := b.toCoefficients.supportedTestImage G
  have h1 := core.one_mem
  rw [hF] at h1
  have hb : ∀ i ∈ G, (b.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    intro i hi
    change (((c i)⁻¹ : Kˣ).val • a.U i).transpose ∈ _
    rw [transpose_smul]
    exact Submodule.smul_mem _ _ (h i hi)
  have sub : a.toCoefficients.supportedTests G ≤ T := by
    intro C hc
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    change (a.toCoefficients.rescale c).gamma C i = 0
    rw [Coefficients.gamma_rescale,LinearMap.comp_apply]
    change (c i).val * a.toCoefficients.gamma C i = 0
    rw [(Coefficients.mem_supportedTests _ _ _).mp hc i hi,mul_zero]
  have high : 8 ≤ finrank K T := Nat.le_trans big (Submodule.finrank_mono sub)
  have one : RectBound K 1 16 := by
    intro n q
    have d := q.toCoefficients.gamma.range.finrank_le
    rw [q.finrank_range_gamma,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at d
    exact d
  have ext := external b L G hb dl (r:=16) one
  rw [hr] at ext
  have int := b.supportedTests_internal_budget_of_hyperplane G η hη h1
  rw [Fintype.card_fin] at int
  have cap := b.supportedTests_capacity L G hb
  rw [dl] at cap
  change G.ncard + 4*3 + 16 ≤ 39 + finrank K T at ext
  change finrank K T + 4 * finrank K M ≤ G.ncard + finrank K M at int
  change finrank K T ≤ 3 * finrank K M at cap
  have dm : finrank K M = 3 := by omega
  have cost := core_cost b G L M dl dm T high
    (fun C hc => b.supportedTests_columns _ _ hb ⟨C,hc⟩)
    (fun C hc => (mem_matricesInto _ _).mpr
      (le_iSup (fun D : T => D.val.vecMulLinear.range) ⟨C,hc⟩))
    (fun C hc => (Coefficients.mem_supportedTests _ _ _).mp hc)
  omega

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.budget

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


def pairing (T : Submodule K (M4 K)) : M4 K →ₗ[K] Dual K T :=
  ((LinearMap.compRight K (Matrix.traceLinearMap (Fin 4) K K)).comp
    ((LinearMap.mul K (M4 K)).comp ((Matrix.transposeLinearEquiv _ _ K K).toLinearMap.comp
      T.subtype))).flip

theorem nine [Infinite K] (A : Narrow a η S) (pn : p ≠ 0)
    (T : Submodule K (M4 K))
    (all : ∀ i, a.U i ∉ T → ∀ x, a.toCoefficients.gamma (vecMulVec p x) i = 0) :
    9 ≤ finrank K T := by
  let b := a.rotate.rotate.reflect
  let G := {i | a.U i ∉ T}
  let L := coordinateHyperplane p
  have hn : b.toCoefficients.NonzeroTerms := by
    intro i
    obtain ⟨u,v,w⟩ := A.data.win.prep.hn i
    exact ⟨fun e => w (transpose_injective (e.trans transpose_zero.symm)),
      fun e => v (transpose_injective (e.trans transpose_zero.symm)),
      fun e => u (transpose_injective (e.trans transpose_zero.symm))⟩
  have dl : finrank K L = 3 := Nat.add_right_cancel (hyper_dim _ pn)
  have cols : ∀ i ∈ G, (b.U i).transpose ∈ matricesInto (S:=Fin 4) L := by
    intro i hi
    change (a.W i).transpose.transpose ∈ _
    rw [transpose_transpose]
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    change p ⬝ᵥ (x ᵥ* a.W i) = 0
    have h : trace (a.W i * vecMulVec p x) = 0 := all i hi x
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec] at h
    rw [dotProduct_comm]
    exact h
  have sub : (pairing T).ker ≤ b.toCoefficients.supportedTests G := by
    intro C hc
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    have m : a.U i ∈ T := by_contra hi
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hc) (⟨_,m⟩ : T)
  have hi := (Submodule.finrank_mono sub).trans (budget b hn A.data.size G L dl cols)
  have lo := (pairing T).range.finrank_le
  have dim := (pairing T).finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq] at lo
  rw [show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at dim
  omega

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.nine

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


abbrev axis (p : V K) := Submodule.span K {p}

def project (p : V K) : M4 K →ₗ[K] V K →ₗ[K] (V K ⧸ axis p) :=
  ((axis p).mkQ.compRight K).comp Matrix.toLin'.toLinearMap

theorem project_apply (p : V K) (C : M4 K) (v : V K) :
    project p C v = (axis p).mkQ (C *ᵥ v) := rfl

theorem project_zero (p x : V K) : vecMulVec p x ∈ (project p).ker := by
  apply LinearMap.ext
  intro v
  rw [project_apply,vecMulVec_mulVec,op_smul_eq_smul]
  exact (Submodule.Quotient.mk_eq_zero (axis p)).mpr
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem project_cap (pn : p ≠ 0) : finrank K (project p).ker ≤ 4 := by
  let F : V K →ₗ[K] M4 K := vecMulVecBilin K K p
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ pn
  have sub : (project p).ker ≤ F.range := by
    intro C hc
    refine ⟨x ᵥ* C,?_⟩
    apply Matrix.ext_of_mulVec_single
    intro j
    have z : (axis p).mkQ (C *ᵥ Pi.single j 1) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hc) (Pi.single j 1)
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero (axis p)).mp z)
    change vecMulVec p (x ᵥ* C) *ᵥ Pi.single j 1 = _
    rw [vecMulVec_mulVec,op_smul_eq_smul,← dotProduct_mulVec,← hk,
      dotProduct_smul,hx,smul_eq_mul,mul_one]
  exact (Submodule.finrank_mono sub).trans ((LinearMap.finrank_range_le F).trans
    (by simp [V]))

theorem fixed_plane (A : Narrow a η S) (pn : p ≠ 0) {b : V K} (bn : b ≠ 0)
    (supp : ∀ i ∉ G, a.toCoefficients.gamma (vecMulVec p b) i = 0)
    (small : finrank K (evaluated a η G) ≤ 2)
    (big : 2 ≤ finrank K ((labelsGroup a G).map (project p))) :
    ∃ P : Submodule K (V K), finrank K P = 2 ∧
      ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) P := by
  let L := axis p
  let D := (labelsGroup a G).map (project p)
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) _
  have core : p ∈ groupCore a G := by
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ bn
    intro y
    have mem := a.mul_mem_span_of_gamma_supported G _ supp (vecMulVec x y)
    rw [vecMulVec_mul,vecMul_vecMulVec,dotProduct_comm b x,hx,one_smul] at mem
    exact mem
  have low (v : V K) : finrank K (D.subtype.flip v).range ≤ 1 := by
    by_cases vn : v = 0
    · rw [vn,map_zero,LinearMap.range_zero,finrank_bot];omega
    have le : L ≤ evaluated a v G :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (core_le a _ vn _ core)
    have k := count_kernel L.mkQ (evaluated a v G)
    rw [Submodule.ker_mkQ,inf_eq_right.mpr le,show finrank K L = 1 from finrank_span_singleton pn] at k
    have e := Four.bounded_eval A.data.max small v
    have sub : (D.subtype.flip v).range ≤ (evaluated a v G).map L.mkQ := by
      rintro _ ⟨⟨_,C,hC,rfl⟩,rfl⟩
      rw [← group_range]
      exact ⟨_,⟨⟨_,hC⟩,rfl⟩,rfl⟩
    exact (Submodule.finrank_mono sub).trans
      ((show ∀ d h : ℕ, d+1=h → h ≤ 2 → d ≤ 1 by omega) _ _ k e)
  obtain ⟨M,dm,sub⟩ := rank_one_image D.subtype.flip big low
    (fun x h => Subtype.ext (LinearMap.ext h))
  let P := M.comap L.mkQ
  have d := count_kernel L.mkQ P
  have sub' : L ≤ P := by
    intro x hx
    change L.mkQ x ∈ M
    rw [show L.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hx]
    exact M.zero_mem
  rw [show P.map L.mkQ = M from Submodule.map_comap_eq_of_surjective L.mkQ_surjective M,
    Submodule.ker_mkQ,inf_eq_right.mpr sub',show finrank K L = 1 from finrank_span_singleton pn,dm] at d
  refine ⟨P,d.symm,?_⟩
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  rw [vecMulLinear_apply,vecMul_transpose]
  exact sub v ⟨⟨_,a.U i,Submodule.subset_span ⟨i,hi,rfl⟩,rfl⟩,rfl⟩

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.fixed_plane

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


theorem pair (pn : p ≠ 0)
    (big : 2 ≤ finrank K ((labelsGroup a G).map (project p))) :
    ∃ J ⊆ G, J.ncard = 2 ∧ finrank K (WideFour.thrown a J p) = 0 := by
  let Q := project p
  have first : ∃ i ∈ G, Q (a.U i) ≠ 0 := by
    by_contra! none
    have sub : (labelsGroup a G).map Q = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact none _ hi
    change 2 ≤ finrank K ((labelsGroup a G).map Q) at big
    rw [sub,finrank_bot] at big
    contradiction
  obtain ⟨i,hi,non⟩ := first
  let L := Submodule.span K {Q (a.U i)}
  have second : ∃ j ∈ G, Q (a.U j) ∉ L := by
    by_contra! none
    have sub : (labelsGroup a G).map Q ≤ L := by
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact none _ hj
    have k := big.trans (Submodule.finrank_mono sub)
    rw [show finrank K L = 1 from finrank_span_singleton non] at k
    contradiction
  obtain ⟨j,hj,bad⟩ := second
  have dif : i ≠ j := by rintro rfl; exact bad (Submodule.mem_span_singleton_self _)
  refine ⟨{i,j},Set.pair_subset hi hj,Set.ncard_pair dif,?_⟩
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro y hy
  change vecMulVec p y ∈ labelsGroup a {i,j} at hy
  rw [labelsGroup,Set.image_insert_eq,Set.image_singleton] at hy
  obtain ⟨c,d,h⟩ := Submodule.mem_span_pair.mp hy
  have z : Q (vecMulVec p y) = 0 := project_zero _ _
  rw [← h,map_add,map_smul,map_smul] at z
  have dz : d = 0 := by
    by_contra dn
    apply bad
    apply (Submodule.smul_mem_iff L dn).mp
    rw [eq_neg_of_add_eq_zero_right z]
    exact L.neg_mem (L.smul_mem c (Submodule.mem_span_singleton_self _))
  rw [dz,zero_smul,add_zero] at h z
  have cz := (smul_eq_zero.mp z).resolve_right non
  rw [cz,zero_smul] at h
  exact ((outerProduct_eq_zero_iff _ _).mp h.symm).resolve_left pn

theorem single [Infinite K] (A : Narrow a η S) (pn : p ≠ 0) {b : V K} (bn : b ≠ 0)
    (supp : ∀ i ∉ G, a.toCoefficients.gamma (vecMulVec p b) i = 0)
    (small : finrank K (evaluated a η G) ≤ 2) :
    finrank K ((labelsGroup a G).map (project p)) ≤ 1 := by
  by_contra! big
  obtain ⟨P,dp,col⟩ := fixed_plane A pn bn supp small big
  have up := external a P G col dp (r:=26) at_two
  rw [A.data.size] at up
  have cap := supported_one A.rect A.data.win.prep.hn A.data.size A.data.max small
  obtain ⟨J,sub,card,zero⟩ := pair pn big
  have low := WideFour.outside_cost (G:=G \ J) A.data A.rect bn (J:=J) (p:=p)
    (fun i hi => supp i (fun h => hi (by
      by_cases k : i ∈ J
      · exact Or.inr k
      exact Or.inl ⟨h,k⟩))) (zero.le.trans (by decide))
  have n := Set.ncard_sdiff_add_ncard_of_subset sub
  omega

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.single

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


theorem four_parts [Infinite K] (A : Narrow a η S) (pn : p ≠ 0)
    (H : Fin 4 → Set I)
    (part : ∀ j, ∃ b : V K, b ≠ 0 ∧
      ∀ i ∉ H j, a.toCoefficients.gamma (vecMulVec p b) i = 0)
    (small : ∀ j, finrank K (evaluated a η (H j)) ≤ 2)
    (all : ∀ i, (∀ j, i ∉ H j) → ∀ x, a.toCoefficients.gamma (vecMulVec p x) i = 0) :
    False := by
  let D := fun j => (labelsGroup a (H j)).map (project p)
  have lines : ∀ j, ∃ z, D j ≤ Submodule.span K {z} := by
    intro j
    by_cases e : D j = ⊥
    · exact ⟨0,by rw [e];exact bot_le⟩
    obtain ⟨b,bn,supp⟩ := part j
    have h : finrank K (D j) ≤ 1 := single A pn bn supp (small j)
    obtain ⟨z,hz,zn⟩ := (D j).ne_bot_iff.mp e
    exact ⟨z,(Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
      (by rw [finrank_span_singleton zn];exact h)).ge⟩
  choose z sub using lines
  let Y := Submodule.span K (Set.range z)
  let T := Y.comap (project p)
  have dy : finrank K Y ≤ 4 := (finrank_range_le_card z).trans (Fintype.card_fin 4).le
  have low : 9 ≤ finrank K T := by
    apply nine A pn
    intro i hi
    apply all
    intro j hj
    apply hi
    have mem : project p (a.U i) ∈ D j := ⟨_,Submodule.subset_span ⟨i,hj,rfl⟩,rfl⟩
    exact (Submodule.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_range_self j : z j ∈ Set.range z))) (sub j mem)
  have eq := count_kernel (project p) T
  have h := (Submodule.finrank_mono (Submodule.map_comap_le (project p) Y)).trans dy
  have cap := (Submodule.finrank_mono (show T ⊓ (project p).ker ≤ (project p).ker from
    inf_le_right)).trans (project_cap pn)
  change finrank K (T.map (project p)) ≤ 4 at h
  omega

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.four_parts

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased

section
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def index (T : X →ₗ[K] I → K) (e : Fin 4 → I) : X →ₗ[K] Fin 4 → K :=
  LinearMap.pi fun j => (LinearMap.proj (e j)).comp T

theorem indexed (T : X →ₗ[K] I → K) (dim : finrank K X = 4) (inj : Function.Injective T) :
    ∃ e : Fin 4 → I, Function.Bijective (index T e) := by
  let t : I → Dual K X := fun i => (LinearMap.proj i).comp T
  obtain ⟨ι,a,ai,span,li⟩ := exists_linearIndependent' K t
  let _ := Fintype.ofInjective a ai
  let U : X →ₗ[K] ι → K := LinearMap.pi (t ∘ a)
  have ui : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x zero
    let F : Dual K X →ₗ[K] K := LinearMap.applyₗ x
    have le : Submodule.span K (Set.range (t ∘ a)) ≤ F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun zero i
    rw [span] at le
    apply inj
    rw [map_zero]
    funext i
    exact le (Submodule.subset_span (Set.mem_range_self i))
  have hi := LinearMap.finrank_le_finrank_of_injective ui
  have low := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,dim] at hi
  rw [Subspace.dual_finrank_eq,dim] at low
  let E := Fintype.equivFinOfCardEq (le_antisymm low hi)
  refine ⟨a ∘ E.symm,?_⟩
  have h : Function.Injective (index T (a ∘ E.symm)) := by
    intro x y e
    apply ui
    funext i
    obtain ⟨j,rfl⟩ := E.symm.surjective i
    exact congrFun e j
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim,Module.finrank_fintype_fun_eq_card,Fintype.card_fin])).mp h⟩

theorem chosen (T : X →ₗ[K] I → K) (dim : finrank K X = 4) (inj : Function.Injective T) :
    ∃ (e : Fin 4 → I) (x : Fin 4 → X), LinearIndependent K x ∧
      Function.Injective (index T e) ∧ ∀ j, index T e (x j) = Pi.single j 1 := by
  obtain ⟨e,h⟩ := indexed T dim inj
  let E := LinearEquiv.ofBijective (index T e) h
  let x := fun j : Fin 4 => E.symm (Pi.single j 1)
  have eq (j) : index T e (x j) = Pi.single j 1 := E.apply_symm_apply _
  refine ⟨e,x,LinearIndependent.of_comp (index T e) ?_,h.1,eq⟩
  rw [show index T e ∘ x = ⇑(Pi.basisFun K (Fin 4)) by
    funext j;rw [Function.comp_apply,eq,Pi.basisFun_apply]]
  exact (Pi.basisFun _ _).linearIndependent


end

theorem full_support [Infinite K] (I0 : Set I)
    (mask : ∀ i, i ∈ I0 ↔ ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0) :
    ∃ u : V K, p ⬝ᵥ u = 0 ∧ ∀ i ∉ I0, words a η u i ≠ 0 := by
  let L := coordinateHyperplane p
  let Q := fun i : ↥I0ᶜ => ((LinearMap.proj i.val).comp ((words a η).domRestrict L)).ker
  have proper (i : ↥I0ᶜ) : Q i ≠ ⊤ := by
    intro e
    apply i.property
    apply (mask _).mpr
    intro v hv
    exact (show (⟨v,hv⟩ : L) ∈ Q i by rw [e];trivial)
  obtain ⟨u,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Q proper
  exact ⟨u,u.property,fun i hi => h ⟨i,hi⟩⟩

theorem eval_two {i : I}
    (drop : ∀ v : V K, p ⬝ᵥ v = 0 → words a η v i = 0 → ∀ j ∈ G, words a η v j = 0) :
    finrank K (evaluated a η G) ≤ 2 := by
  let L := Submodule.span K {p} ⊔ Submodule.span K {pts a η i}
  have d : finrank K L ≤ 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {p})
      (Submodule.span K {pts a η i})
    have h := WideFour.one_or_zero p
    have h' := WideFour.one_or_zero (pts a η i)
    unfold L
    omega
  have sub : evaluated a η G ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    by_contra bad
    obtain ⟨v,nz,van⟩ := separate_row L (pts a η j) bad
    have pv := van _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    have iv := van _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have zero := drop v pv (by rw [words_apply,dotProduct_comm];exact iv) j hj
    rw [words_apply,dotProduct_comm] at zero
    exact nz zero
  exact (Submodule.finrank_mono sub).trans d

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.chosen
#print axioms Length39.Four.Relations.Erased.eval_two

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


variable {W : Submodule K (I → K)} {u : V K}

def gate (a : Square K I) (p : V K) (I0 : Set I) : V K →ₗ[K] I → K :=
  LinearMap.pi fun i => if i ∈ I0 then 0 else (LinearMap.proj i).comp
    (a.toCoefficients.gamma.comp (vecMulVecBilin K K p))

theorem gate_val {i : I} (out : i ∉ I0) (x : V K) :
    gate a p I0 x i = a.toCoefficients.gamma (vecMulVec p x) i := by
  rw [gate,LinearMap.pi_apply,ite_eq_right out]
  rfl

abbrev read (a : Square K I) (η u : V K) (W : Submodule K (I → K)) :=
  (LinearMap.mul K (I → K) (words a η u)).domRestrict W

theorem read_inj
    (off : ∀ w ∈ W, ∀ i ∈ I0, w i = 0)
    (live : ∀ i ∉ I0, words a η u i ≠ 0) :
    Function.Injective (read a η u W) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w z
  apply Subtype.ext
  funext i
  by_cases m : i ∈ I0
  · exact off _ w.property _ m
  have van : words a η u i * w.val i = 0 := congrFun z i
  exact (mul_eq_zero.mp van).resolve_left (live _ m)

theorem read_sub
    (off : ∀ w ∈ W, ∀ i ∈ I0, w i = 0)
    (lift : ∀ w ∈ W, ∀ v, p ⬝ᵥ v = 0 → ∃ x : V K,
      ∀ i ∉ I0, a.toCoefficients.gamma (vecMulVec p x) i = words a η v i * w i)
    (pu : p ⬝ᵥ u = 0) :
    (read a η u W).range ≤ (gate a p I0).range := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,hx⟩ := lift _ w.property _ pu
  refine ⟨x,?_⟩
  funext i
  by_cases hi : i ∈ I0
  · change gate a p I0 x i = words a η u i * w.val i
    rw [gate,LinearMap.pi_apply,ite_eq_left hi,off _ w.property _ hi,mul_zero]
    rfl
  rw [gate_val hi]
  exact hx i hi

theorem select_basis
    (big : 4 ≤ finrank K W) (inj : Function.Injective (read a η u W))
    (sub : (read a η u W).range ≤ (gate a p I0).range) :
    (read a η u W).range = (gate a p I0).range ∧
    ∃ (e : Fin 4 → I) (w : Fin 4 → W),
      Submodule.span K (Set.range w) = ⊤ ∧
      Function.Injective (index (read a η u W) e) ∧
      ∀ j, index (read a η u W) e (w j) = Pi.single j 1 := by
  have le := LinearMap.finrank_range_le (gate a p I0)
  rw [show finrank K (V K) = 4 by simp [V]] at le
  have hi := (Submodule.finrank_mono sub).trans le
  rw [LinearMap.finrank_range_of_inj inj] at hi
  have dim := le_antisymm hi big
  obtain ⟨e,w,li,good,eq⟩ := chosen _ dim inj
  refine ⟨Submodule.eq_of_le_of_finrank_le sub ?_,e,w,?_,good,eq⟩
  · rw [LinearMap.finrank_range_of_inj inj,dim]
    exact le
  exact li.span_eq_top_of_card_eq_finrank ((Fintype.card_fin 4).trans dim.symm)

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.select_basis

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

namespace Erased


variable {W : Submodule K (I → K)} {u : V K}
variable {e : Fin 4 → I} {w : Fin 4 → W}

theorem small_parts
    (mask : ∀ i, i ∈ I0 ↔ ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (off : ∀ z ∈ W, ∀ i ∈ I0, z i = 0)
    (live : ∀ i ∉ I0, words a η u i ≠ 0)
    (good : Function.Injective (index (read a η u W) e))
    (eq : ∀ j, index (read a η u W) e (w j) = Pi.single j 1)
    (closed : ∀ v, p ⬝ᵥ v = 0 → (read a η v W).range ≤ (read a η u W).range)
    (j : Fin 4) :
    finrank K (evaluated a η (I0 ∪ {i | (w j).val i ≠ 0})) ≤ 2 := by
  apply eval_two (i:=e j)
  intro v pv vz
  obtain ⟨z,hz⟩ := closed v pv (show read a η v W (w j) ∈ (read a η v W).range from ⟨_,rfl⟩)
  have zero : z = 0 := by
    apply good
    rw [map_zero]
    funext k
    change read a η u W z (e k) = 0
    rw [hz]
    change words a η v (e k) * (w j).val (e k) = 0
    by_cases kj : k = j
    · rw [kj,vz,zero_mul]
    have d : words a η u (e k) * (w j).val (e k) = 0 :=
      (congrFun (eq j) k).trans (Pi.single_eq_of_ne kj _)
    have kill : (w j).val (e k) = 0 := by
      by_cases m : e k ∈ I0
      · exact off _ (w j).property _ m
      exact (mul_eq_zero.mp d).resolve_left (live _ m)
    rw [kill,mul_zero]
  rw [zero,map_zero] at hz
  rintro i (hi|hi)
  · exact (mask i).mp hi v pv
  have drop : words a η v i * (w j).val i = 0 := congrFun hz.symm i
  exact (mul_eq_zero.mp drop).resolve_right hi

theorem cover
    (span : Submodule.span K (Set.range w) = ⊤)
    (all : (gate a p I0).range ≤ (read a η u W).range)
    (i : I) (out : ∀ j, i ∉ I0 ∪ {k | (w j).val k ≠ 0}) (x : V K) :
    a.toCoefficients.gamma (vecMulVec p x) i = 0 := by
  have vanish : Submodule.span K (Set.range w) ≤
      ((LinearMap.proj i).comp W.subtype).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact by_contra (fun h => out j (.inr h))
  obtain ⟨z,hz⟩ := all (show gate a p I0 x ∈ (gate a p I0).range from ⟨_,rfl⟩)
  have h : z.val i = 0 := vanish (show z ∈ Submodule.span K (Set.range w) by rw [span];trivial)
  have hi : i ∉ I0 := fun m => out 0 (.inl m)
  rw [← gate_val hi,← hz]
  change words a η u i * z.val i = 0
  rw [h,mul_zero]

end Erased
end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Erased.small_parts

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

open Length39.Four.Relations.Erased


/-- Puncturing at the labels vanishing on a fixed hyperplane leaves
at most three independent kernel words of the indicated form. -/
theorem puncture_kernel [Infinite K] (A : Narrow a η S) (p : V K) (pn : p ≠ 0) (I0 : Set I)
    (mask : ∀ i, i ∈ I0 ↔ ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (W : Submodule K (I → K))
    (off : ∀ w ∈ W, ∀ i ∈ I0, w i = 0)
    (lift : ∀ w ∈ W, ∀ v, p ⬝ᵥ v = 0 → ∃ x : V K, ∀ i ∉ I0,
      a.toCoefficients.gamma (vecMulVec p x) i = words a η v i * w i) :
    finrank K W ≤ 3 := by
  by_contra! big
  obtain ⟨u,pu,live⟩ := full_support I0 mask
  obtain ⟨same,e,w,span,good,eq⟩ :=
    select_basis big (read_inj off live) (read_sub off lift pu)
  let H : Fin 4 → Set I := fun j => I0 ∪ {i | (w j).val i ≠ 0}
  apply four_parts A pn H
  · intro j
    obtain ⟨b,hb⟩ := same.le
      (show Erased.read a η u W (w j) ∈ (Erased.read a η u W).range from ⟨_,rfl⟩)
    refine ⟨b,?_,?_⟩
    · intro z
      rw [z,map_zero] at hb
      have h : 0 = (1:K) := (congrFun hb (e j)).trans
        ((congrFun (eq j) j).trans (Pi.single_eq_same _ _))
      exact zero_ne_one h
    intro i hi
    have out : i ∉ I0 := fun m => hi (.inl m)
    have zero : (w j).val i = 0 := by_contra (fun h => hi (.inr h))
    rw [← gate_val out,hb]
    change words a η u i * (w j).val i = 0
    rw [zero,mul_zero]
  · exact small_parts mask off live good eq (fun v pv => (read_sub off lift pv).trans same.ge)
  exact cover span same.ge

end
end Length39.Four.Relations
#print axioms Length39.Four.Relations.puncture_kernel
