module

public import OneGeneric40

@[expose] public section

/-! A normalized class meeting the exceptional column line has either
independent second labels or only two labels. In the latter case the
mixed marker identity can be tested after separating the first labels. -/
namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
namespace MarkerPair


theorem as_axis (ht : p ⬝ᵥ t = 1)
    (mask : ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0) :
    a.U i *ᵥ η = words a η t i • p := by
  have m : pts a η i ∈ Submodule.span K {p} := by
    by_contra out
    obtain ⟨v,nz,zero⟩ := separate_row _ _ out
    have e := mask v (zero _ (Submodule.mem_span_singleton_self _))
    rw [words_apply,dotProduct_comm] at e
    exact nz e
  obtain ⟨k,eq⟩ := Submodule.mem_span_singleton.mp m
  change pts a η i = _
  rw [words_apply,← eq,dotProduct_smul,dotProduct_comm t p,ht,smul_eq_mul,mul_one]

theorem scale_val {r : V K} {c : K}
    (align : a.W i = vecMulVec s r) (col : C *ᵥ s = c • p) :
    a.toCoefficients.gamma C i = c * (r ⬝ᵥ p) := by
  change trace (a.W i * C) = _
  rw [align,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,
    col,dotProduct_smul,smul_eq_mul]

theorem weight {c : K} (ht : p ⬝ᵥ t = 1)
    (mask : ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (aligned : ∃ r, a.W i = vecMulVec s r) (col : C *ᵥ s = c • p) :
    c • ((a.W i * a.U i) *ᵥ η) = (words a η t i * a.toCoefficients.gamma C i) • s := by
  obtain ⟨r,h⟩ := aligned
  rw [← mulVec_mulVec,as_axis ht mask,scale_val h col,h,mulVec_smul,vecMulVec_mulVec,
    op_smul_eq_smul,← mul_smul,← mul_smul]
  congr 1
  ring

end MarkerPair
end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.MarkerPair.weight

namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
namespace MarkerPair


theorem vanish (gen : Generic a η) (ht : p ⬝ᵥ t = 1)
    (mask : ∀ i ∈ G, ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (aligned : ∀ i ∈ G, ∃ r, a.W i = vecMulVec s r)
    {c : K} (cn : c ≠ 0) (col : C *ᵥ s = c • p)
    (zero : ∑ i : G, (words a η t i.val * a.toCoefficients.gamma C i.val) • a.V i.val = 0)
    (m : Fin 4) (θ : V K) : marker a G m θ = 0 := by
  apply gen
  apply (smul_eq_zero.mp (show c • marker a G m η = 0 from ?_)).resolve_left cn
  rw [marker,LinearMap.sum_apply,Finset.smul_sum,← smul_zero (s m),← zero,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change c • (((a.W k.val * a.U k.val) *ᵥ η) m • a.V k.val) = _
  have e := congrFun (weight ht (mask _ k.property) (aligned _ k.property) col) m
  simp only [Pi.smul_apply,smul_eq_mul] at e
  rw [← mul_smul,← mul_smul,e,mul_comm (s m)]

theorem one_value (A : Narrow a η S) (hi : i ∈ G) (ht : p ⬝ᵥ t = 1)
    (mask : ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (same : ∀ j ∈ G, a.U j = a.U i)
    (zero : ∑ k : G, (words a η t k.val * a.toCoefficients.gamma C k.val) • a.V k.val = 0) :
    a.toCoefficients.gamma C i = 0 := by
  have non : words a η t i ≠ 0 := by
    intro z
    have e := as_axis ht mask
    rw [z,zero_smul] at e
    obtain ⟨u,one⟩ := a.exists_normalizing_row η A.data.win.prep.hη A.data.win.prep.h1
    have h := one i
    rw [e,dotProduct_zero] at h
    exact zero_ne_one h
  obtain ⟨B,hB⟩ := beta_match a A.data.size G
    (fun k hk j hj => (same j hj).trans (same k hk).symm) (Pi.single i 1)
  have eq := congrArg (fun X => trace (X * B)) zero
  rw [Matrix.sum_mul,trace_sum,Matrix.zero_mul,trace_zero] at eq
  have val (k : G) : trace (a.V k.val * B) = if (⟨i,hi⟩ : G) = k then 1 else 0 := by
    change a.toCoefficients.beta B k.val = _
    rw [hB _ k.property,Pi.single_apply]
    simp [Subtype.ext_iff,eq_comm]
  simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,val,mul_ite,mul_one,mul_zero] at eq
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)] at eq
  exact (mul_eq_zero.mp eq).resolve_left non

end MarkerPair
end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.MarkerPair.one_value

namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
namespace MarkerPair


theorem separate (A : Narrow a η S) (cl : High39.Last.Class a η G)
    (hi : i ∈ G) (hj : j ∈ G) (ne : a.U j ≠ a.U i) :
    ∃ θ, a.U j *ᵥ θ = 0 ∧ a.U i *ᵥ θ = a.U i *ᵥ η := by
  have same := cl.columns hj hi
  have prop := A.data.win.prep.hdir j i (by intro x y;rw [same,mul_comm])
  obtain ⟨l,r⟩ := common_columns _ _ η _ (pts_nonzero A.data.win.prep i) same rfl ne prop
  obtain ⟨d,dif⟩ := not_forall.mp (mt Matrix.ext_of_mulVec_single ne)
  let x : V K := Pi.single d 1
  have ml : a.U j *ᵥ x ∈ Submodule.span K {pts a η i} := by
    rw [← vecMul_transpose]
    exact (mem_matricesInto _ _).mp l ⟨x,rfl⟩
  have mr : a.U i *ᵥ x ∈ Submodule.span K {pts a η i} := by
    rw [← vecMul_transpose]
    exact (mem_matricesInto _ _).mp r ⟨x,rfl⟩
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp ml
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp mr
  have nz : m-k ≠ 0 := sub_ne_zero.mpr (fun e => dif (hk.symm.trans (e ▸ hm)))
  change k • (a.U i *ᵥ η) = a.U j *ᵥ x at hk
  change m • (a.U i *ᵥ η) = a.U i *ᵥ x at hm
  refine ⟨(m-k)⁻¹ • (x-k • η),?_,?_⟩
  · rw [mulVec_smul,mulVec_sub,mulVec_smul,same,hk,sub_self,smul_zero]
  rw [mulVec_smul,mulVec_sub,mulVec_smul,← hm,← sub_smul,inv_smul_smul₀ nz]

theorem isolate (A : Narrow a η S) (cl : High39.Last.Class a η G)
    (hi : i ∈ G) (hj : j ∈ G) (ne : a.U j ≠ a.U i) (few : G.ncard ≤ 2)
    (van : ∀ m θ, marker a G m θ = 0) : (a.W i * a.U i) *ᵥ η = 0 := by
  obtain ⟨θ,hjθ,hiθ⟩ := separate A cl hi hj ne
  have ij : i ≠ j := by rintro rfl;exact ne rfl
  have e : {i,j} = G := Set.eq_of_subset_of_ncard_le (Set.pair_subset hi hj)
    (by rw [Set.ncard_pair ij];exact few)
  funext m
  have z := van m θ
  rw [marker,LinearMap.sum_apply,Finset.sum_eq_single_of_mem (⟨i,hi⟩ : G)
    (Finset.mem_univ _)] at z
  · change ((a.W i * a.U i) *ᵥ θ) m • a.V i = 0 at z
    rw [← mulVec_mulVec,hiθ,mulVec_mulVec] at z
    exact (smul_eq_zero.mp z).resolve_right (A.data.win.prep.hn i).2.1
  intro k _ kn
  have k' : k.val ∈ ({i,j} : Set I) := e.ge k.property
  have id : k.val = j := (Set.mem_insert_iff.mp k').resolve_left (fun h => kn (Subtype.ext h))
  change ((a.W k.val * a.U k.val) *ᵥ θ) m • a.V k.val = 0
  rw [id,← mulVec_mulVec,hjθ,mulVec_zero,Pi.zero_apply,zero_smul]

end MarkerPair
end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.MarkerPair.isolate

namespace Length39.Four.Relations.Global
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p : V K} {S : Set (V K)} {I0 G : Set I}

variable {s t : V K} {C : M4 K} {i j : I}
open MarkerPair


theorem pair_zero [Infinite K] (A : Narrow a η S) (gen : Generic a η)
    (p s t : V K) (_pn : p ≠ 0) (sn : s ≠ 0) (ht : p ⬝ᵥ t = 1) (G : Set I)
    (cl : High39.Last.Class a η G)
    (mask : ∀ i ∈ G, ∀ v, p ⬝ᵥ v = 0 → words a η v i = 0)
    (aligned : ∀ i ∈ G, ∃ r, a.W i = vecMulVec s r) (C : M4 K)
    (col : C *ᵥ s ∈ Submodule.span K {p})
    (zero : ∑ i : G, (words a η t i.val * a.toCoefficients.gamma C i.val) • a.V i.val = 0) :
    ∀ i ∈ G, a.toCoefficients.gamma C i = 0 := by
  intro i hi
  by_cases same : ∀ j ∈ G, a.U j = a.U i
  · exact one_value A hi ht (mask _ hi) same zero
  have few := (Four.split cl A.rect A.data.win.prep A.data.size i hi).resolve_left same
  push Not at same
  obtain ⟨j,hj,ne⟩ := same
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp col
  have h := weight ht (mask _ hi) (aligned _ hi) hc.symm
  have z : c • ((a.W i * a.U i) *ᵥ η) = 0 := by
    by_cases cn : c = 0
    · rw [cn,zero_smul]
    rw [isolate A cl hi hj ne few (vanish gen ht mask aligned cn hc.symm zero),smul_zero]
  rw [h] at z
  have kv := (smul_eq_zero.mp z).resolve_right sn
  apply (mul_eq_zero.mp kv).resolve_left
  intro k
  have e := as_axis ht (mask i hi)
  rw [k,zero_smul] at e
  exact pts_nonzero A.data.win.prep i e

end
end Length39.Four.Relations.Global
#print axioms Length39.Four.Relations.Global.pair_zero
