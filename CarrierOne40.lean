module

public import BasisTwelve40

@[expose] public section

/-! A singular test on one more coordinate has very few active basis
coordinates. The inactive coordinates all have rows in the image of
the kernel of that test under the original test. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {B : Set I} {H : Submodule K (V K)}
variable {i j : I} {C D : M4 K}


abbrev gapRows (C D : M4 K) := D.vecMulLinear.ker.map C.vecMulLinear
abbrev rowBlock (H : Submodule K (V K)) := matricesInto (S:=Fin 4) H

structure Exchange (a : Square K I) (H : Submodule K (V K)) (B : Set I)
    (j : I) (C D : M4 K) : Prop extends Twelve a H B where
  out : j ∉ B
  extcol : (a.U j).transpose ∈ rowBlock H
  base : C ∈ a.toCoefficients.supportedTests B
  nz : C ≠ 0
  added : D ∈ a.toCoefficients.supportedTests (insert j B)
  non : D ≠ 0
  lo : finrank K D.vecMulLinear.range ≤ 2

namespace Exchange
variable (E : Exchange a H B j C D)
include E

theorem base_rank : finrank K C.vecMulLinear.range = 3 :=
  E.toTwelve.test_rank E.base E.nz

omit [Infinite K] in
theorem combined : ∀ i ∈ insert j B, (a.U i).transpose ∈ rowBlock H := by
  intro i h
  rcases Set.mem_insert_iff.mp h with rfl|hi
  · exact E.extcol
  exact E.cols i hi

omit [Infinite K] in
theorem original : C ∈ a.toCoefficients.supportedTests (insert j B) :=
  (Coefficients.mem_supportedTests _ _ _).mpr fun i hi =>
    (Coefficients.mem_supportedTests _ _ _).mp E.base i fun h => hi (Set.mem_insert_of_mem j h)

omit [Infinite K] in
theorem common_ker (A : M4 K) (ha : A ∈ a.toCoefficients.supportedTests (insert j B)) :
    coordinateOrthogonal H ≤ A.vecMulLinear.ker := by
  have cols := a.supportedTests_columns H _ E.combined ⟨A,ha⟩
  intro x hx
  change x ᵥ* A = 0
  funext k
  have mem : A *ᵥ Pi.single k 1 ∈ H := by
    have h : Pi.single k 1 ᵥ* A.transpose ∈ H :=
      (mem_matricesInto _ _).mp cols ⟨_,rfl⟩
    rwa [vecMul_transpose] at h
  have z : (A *ᵥ Pi.single k 1) ⬝ᵥ x = 0 := hx _ mem
  rwa [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at z

theorem gap_size :
    finrank K (gapRows C D) + finrank K D.vecMulLinear.range = 3 := by
  have dim : finrank K (coordinateOrthogonal H) = 1 := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,E.dim]
  have d := C.vecMulLinear.finrank_range_add_finrank_ker
  rw [E.base_rank,show finrank K (V K) = 4 by simp [V]] at d
  have ker := Submodule.eq_of_le_of_finrank_le (E.common_ker _ E.original) (by omega)
  have sub := ker.ge.trans (E.common_ker _ E.added)
  have part := count_kernel C.vecMulLinear D.vecMulLinear.ker
  rw [inf_eq_right.mpr sub] at part
  have e := D.vecMulLinear.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at e
  unfold gapRows
  omega

omit [Infinite K] in
theorem active_bound (hi : i ∈ B) (on : a.toCoefficients.gamma D i ≠ 0) :
    a.V i ∈ rowBlock D.vecMulLinear.range ⊔ Submodule.span K {a.V j} := by
  obtain ⟨X,nz,h⟩ := E.toTwelve.isolate hi
  apply (Submodule.smul_mem_iff _ (mul_ne_zero on nz)).mp
  apply Submodule.mem_sup.mpr
  have act := product_two E.added hi E.out X h
  refine ⟨X*D,?_, -((a.toCoefficients.gamma D j * a.toCoefficients.alpha X j) • a.V j),?_,?_⟩
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply,← vecMul_vecMul]
    exact ⟨_,rfl⟩
  · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  rw [act,add_neg_cancel_right]

theorem inactive_bound (hi : i ∈ B) (off : a.toCoefficients.gamma D i = 0) :
    a.V i ∈ rowBlock (gapRows C D) := by
  obtain ⟨X,nz,h⟩ := E.toTwelve.isolate hi
  have hj : a.toCoefficients.alpha X j = 0 :=
    h _ (E.toTwelve.inactive E.added E.non E.lo off)
  have kill := product_two E.added hi E.out X h
  rw [hj,off,zero_mul,mul_zero,zero_smul,zero_add,zero_smul] at kill
  have cn := E.toTwelve.live E.base E.nz hi
  apply (Submodule.smul_mem_iff _ (mul_ne_zero cn nz)).mp
  rw [← product_single E.base i X h]
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  rw [vecMulLinear_apply,← vecMul_vecMul]
  refine ⟨v ᵥ* X,?_,rfl⟩
  change v ᵥ* X ᵥ* D = 0
  rw [vecMul_vecMul,kill,vecMul_zero]

theorem inactive_mass :
    12 ≤ 4 * finrank K D.vecMulLinear.range + 1 +
      {i ∈ B | a.toCoefficients.gamma D i = 0}.ncard := by
  let T := {i ∈ B | a.toCoefficients.gamma D i = 0}
  let M := rowBlock D.vecMulLinear.range
  let N := Submodule.span K {a.V j}
  let P := Submodule.span K (a.V '' T)
  have sub : Submodule.span K (a.V '' B) ≤ (M ⊔ N) ⊔ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases off : a.toCoefficients.gamma D i = 0
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,⟨hi,off⟩,rfl⟩)
    exact Submodule.mem_sup_left (E.active_bound hi off)
  have hi := E.toTwelve.twelve_V.trans (Submodule.finrank_mono sub)
  have d := Submodule.finrank_sup_add_finrank_inf_eq M N
  have e := Submodule.finrank_sup_add_finrank_inf_eq (M ⊔ N) P
  have dm : finrank K M = 4 * finrank K D.vecMulLinear.range := finrank_matricesInto _
  have dn : finrank K N = 1 := finrank_span_singleton (E.hn j).2.1
  have dp : finrank K P ≤ T.ncard := a.rotate.finrank_span_coefficients_le_ncard T
  change _ ≤ _ + T.ncard
  omega

theorem one : finrank K D.vecMulLinear.range = 1 := by
  have pos : 0 < finrank K D.vecMulLinear.range := by
    by_contra! h
    have zero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
    exact E.non (rowLinearEquiv.injective (by rw [rowLinearEquiv_apply,map_zero];exact zero))
  have low := E.lo
  by_contra ne
  have dim := E.gap_size
  have dg : finrank K (gapRows C D) = 1 := by omega
  have bound := Length39.row_two a E.rect E.hn E.hr.le
    {i ∈ B | a.toCoefficients.gamma D i = 0} (gapRows C D) dg
    (fun _ h => E.inactive_bound h.1 h.2)
  have cost := E.inactive_mass
  omega

end Exchange
end
end Length39.Three
#print axioms Length39.Three.Exchange.one

/-! No third-dimensional column carrier with twelve independent
coefficients admits one more label. A linear adjustment excludes the
last rank-one case, using only subspace dimensions. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {B : Set I} {H : Submodule K (V K)}
variable {i j : I} {C D : M4 K}


namespace Exchange
variable (E : Exchange a H B j C D)
include E

theorem outside : ¬ D.vecMulLinear.range ≤ gapRows C D := by
  intro sub
  let P := gapRows C D
  let M := rowBlock P
  let N := Submodule.span K {a.V j}
  have small : rowBlock D.vecMulLinear.range ≤ M := by
    intro A ha
    apply (mem_matricesInto _ _).mpr
    exact ((mem_matricesInto _ _).mp ha).trans sub
  have bound : Submodule.span K (a.V '' B) ≤ M ⊔ N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases off : a.toCoefficients.gamma D i = 0
    · exact Submodule.mem_sup_left (E.inactive_bound hi off)
    exact (show rowBlock D.vecMulLinear.range ⊔ N ≤ M ⊔ N from sup_le_sup small le_rfl)
      (E.active_bound hi off)
  have mass := E.toTwelve.twelve_V.trans (Submodule.finrank_mono bound)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq M N
  have dm : finrank K M = 4 * finrank K P := finrank_matricesInto _
  have dn : finrank K N = 1 := finrank_span_singleton (E.hn j).2.1
  have dp : finrank K P + finrank K D.vecMulLinear.range = 3 := E.gap_size
  have dd := E.one
  omega

theorem adjust : ∃ t : K, finrank K (C - t • D).vecMulLinear.range = 2 := by
  let P := gapRows C D
  have dim : finrank K P = 2 := by
    have h := E.gap_size
    rw [E.one] at h
    exact Nat.add_right_cancel h
  let W := a.toCoefficients.supportedTestImage (insert j B)
  have hi := (a.supportedTestImage_mass (insert j B)).trans
    (a.rotate.finrank_span_coefficients_le_ncard _)
  rw [Set.ncard_insert_of_notMem E.out,E.card,Fintype.card_fin] at hi
  have top : finrank K W ≤ 3 := by
    change 4 * finrank K W ≤ _ at hi
    omega
  have inc (T : M4 K) (h : T ∈ a.toCoefficients.supportedTests (insert j B)) :
      T.vecMulLinear.range ≤ W :=
    le_iSup (fun Z : a.toCoefficients.supportedTests (insert j B) =>
      Z.val.vecMulLinear.range) ⟨T,h⟩
  obtain ⟨_,⟨x,rfl⟩,out⟩ := Set.not_subset.mp E.outside
  let y := x ᵥ* D
  have yn : y ≠ 0 := fun h => out (show y ∈ P by rw [h];exact P.zero_mem)
  have mem : y ∈ D.vecMulLinear.range := ⟨x,rfl⟩
  have eq : P ⊔ Submodule.span K {y} = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le
      (show P ≤ W from by rintro _ ⟨z,_,rfl⟩;exact inc _ E.original ⟨z,rfl⟩)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (inc _ E.added mem))))
    rw [Submodule.finrank_sup_span_singleton (show y ∉ P from out),dim]
    exact top
  have line : Submodule.span K {y} = D.vecMulLinear.range :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mem))
      (E.one.le.trans_eq (finrank_span_singleton yn).symm)
  obtain ⟨w,hw,z,hz,e⟩ := Submodule.mem_sup.mp
    (eq.ge (inc _ E.original (show x ᵥ* C ∈ C.vecMulLinear.range from ⟨x,rfl⟩)))
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  let M := C - t • D
  have hit : x ᵥ* M ∈ P := by
    unfold M
    change w + t • (x ᵥ* D) = _ at e
    rw [vecMul_sub,vecMul_smul,← e,add_sub_cancel_right]
    exact hw
  have on (v : V K) (hv : v ∈ D.vecMulLinear.ker) : v ᵥ* M = v ᵥ* C := by
    change v ᵥ* D = 0 at hv
    unfold M
    rw [vecMul_sub,vecMul_smul,hv,smul_zero,sub_zero]
  have im : M.vecMulLinear.range = P := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp
        (line.ge (show v ᵥ* D ∈ D.vecMulLinear.range from ⟨v,rfl⟩))
      have hv : v - s • x ∈ D.vecMulLinear.ker := by
        change (v - s • x) ᵥ* D = 0
        rw [sub_vecMul,smul_vecMul]
        exact sub_eq_zero.mpr hs.symm
      have h : (v - s • x) ᵥ* M ∈ P := ⟨_,hv,(on _ hv).symm⟩
      rw [sub_vecMul,smul_vecMul] at h
      exact (P.sub_mem_iff_left (P.smul_mem s hit)).mp h
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,on _ hv⟩
  exact ⟨t,(congrArg (fun X : Submodule K (V K) => finrank K X) im).trans dim⟩

theorem impossible : False := by
  obtain ⟨t,he⟩ := E.adjust
  have nz : C - t • D ≠ 0 := by
    intro e
    have z : (C - t • D).vecMulLinear = 0 := by rw [e]; ext; simp
    rw [z,LinearMap.range_zero,finrank_bot] at he
    contradiction
  have F : Exchange a H B j C (C-t • D) :=
    ⟨E.toTwelve,E.out,E.extcol,E.base,E.nz,
      Submodule.sub_mem _ E.original (Submodule.smul_mem _ _ E.added),nz,he.le⟩
  exact (by decide : (1:ℕ) ≠ 2) (F.one.symm.trans he)

end Exchange
end
end Length39.Three
#print axioms Length39.Three.Exchange.impossible

/-! Two independent tests on the enlarged support would yield a
singular test by a nonsingular pencil bound. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {B : Set I} {H : Submodule K (V K)}
variable {i j : I} {C D : M4 K}


omit [Infinite K] in
theorem Twelve.complete [IsAlgClosed K] (A : Twelve a H B)
    (hc : (a.U j).transpose ∈ rowBlock H) : j ∈ B := by
  by_contra out
  let G := insert j B
  let T := a.toCoefficients.supportedTests G
  let W := a.toCoefficients.supportedTestImage G
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ rowBlock H := by
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl|h
    · exact hc
    exact A.cols _ h
  have size : G.ncard = 13 := by unfold G;rw [Set.ncard_insert_of_notMem out,A.card]
  have d : 2 ≤ finrank K T := by
    have low := a.supportedTests_exterior_budget H G cols (by rw [A.dim];decide)
    rw [size,A.dim,A.hr,Fintype.card_fin] at low
    change _ ≤ _ + finrank K T at low
    omega
  have dim : finrank K W = 3 := by
    have hi := (a.supportedTestImage_mass G).trans
      (a.rotate.finrank_span_coefficients_le_ncard G)
    rw [size,Fintype.card_fin] at hi
    change 4 * finrank K W ≤ _ at hi
    obtain ⟨C,hC,cn⟩ := A.test_exists
    have mem : C ∈ T := (Coefficients.mem_supportedTests _ _ _).mpr fun i h =>
      (Coefficients.mem_supportedTests _ _ _).mp hC i (fun e => h (Set.mem_insert_of_mem _ e))
    have sub : C.vecMulLinear.range ≤ W :=
      le_iSup (fun Z : T => Z.val.vecMulLinear.range) ⟨C,mem⟩
    have low := Submodule.finrank_mono sub
    rw [A.test_rank hC cn] at low
    omega
  let K0 := coordinateOrthogonal H
  have dk : finrank K K0 = 1 := by
    unfold K0
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,A.dim]
  have ker (C : T) : K0 ≤ C.val.vecMulLinear.ker := by
    have hC := a.supportedTests_columns H G cols C
    intro x hx
    change x ᵥ* C.val = 0
    funext k
    have mem : C.val *ᵥ Pi.single k 1 ∈ H := by
      have h : Pi.single k 1 ᵥ* C.val.transpose ∈ H :=
        (mem_matricesInto _ _).mp hC ⟨_,rfl⟩
      rwa [vecMul_transpose] at h
    have z : (C.val *ᵥ Pi.single k 1) ⬝ᵥ x = 0 := hx _ mem
    rwa [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at z
  obtain ⟨P,hp⟩ := K0.exists_isCompl
  have dp : finrank K P = 3 := by
    have h := Submodule.finrank_add_eq_of_isCompl hp
    rw [dk,show finrank K (V K) = 4 by simp [V]] at h
    omega
  let B' : P →ₗ[K] T →ₗ[K] W :=
    LinearMap.mk₂ K
      (fun x C => ⟨x.val ᵥ* C.val, (show C.val.vecMulLinear.range ≤ W from
        le_iSup (fun Z : T => Z.val.vecMulLinear.range) C) ⟨x.val,rfl⟩⟩)
      (fun x y C => Subtype.ext (add_vecMul C.val x.val y.val))
      (fun t x C => Subtype.ext (smul_vecMul t x.val C.val))
      (fun x C D => Subtype.ext (vecMul_add C.val D.val x.val))
      (fun t x C => Subtype.ext (vecMul_smul x.val t C.val))
  let _ : Nontrivial P := Module.nontrivial_of_finrank_pos (show 0 < finrank K P by omega)
  have bound : finrank K T ≤ 1 := by
    apply finrank_right_le_one_of_nonsingular_bilinear (dp.trans dim.symm) B'
    intro x D zero
    by_cases xn : x = 0
    · exact Or.inl xn
    right
    by_contra dn
    have h : D.val ≠ 0 := fun e => dn (Subtype.ext e)
    have strict : K0 < D.val.vecMulLinear.ker := by
      apply lt_of_le_not_ge (ker D)
      intro le
      exact xn (Subtype.ext ((Submodule.disjoint_def.mp hp.disjoint) _ (le (show
        x.val ∈ D.val.vecMulLinear.ker from congrArg Subtype.val zero)) x.property))
    have cost := Submodule.finrank_lt_finrank_of_lt strict
    rw [dk] at cost
    have eq := D.val.vecMulLinear.finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at eq
    obtain ⟨C,hC,cn⟩ := A.test_exists
    have E : Exchange a H B j C D.val :=
      ⟨A,out,hc,hC,cn,D.property,h,by omega⟩
    exact E.impossible
  omega

omit [Infinite K] in
theorem carrier_one [IsAlgClosed K] (rect : RectBound K 3 33)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39)
    (H : Submodule K (V K)) (B : Set I) (dim : finrank K H = 3)
    (cols : ∀ i ∈ B, (a.U i).transpose ∈ matricesInto (S:=Fin 4) H)
    (full : 12 ≤ finrank K (Submodule.span K (a.U '' B))) :
    finrank K (a.toCoefficients.supportedTests B) ≤ 1 := by
  classical
  obtain ⟨G,sub,_,cover,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset B)
  have upper : finrank K (Submodule.span K (a.U '' G)) ≤ 12 := by
    let e := Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K
    have m : (Submodule.span K (a.U '' G)).map e.toLinearMap ≤ rowBlock H := by
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact cols _ (sub hi)
    have t := Submodule.finrank_mono m
    rw [LinearEquiv.finrank_map_eq,rowBlock,finrank_matricesInto,Fintype.card_fin,dim] at t
    exact t
  have h : finrank K (Submodule.span K (a.U '' G)) = 12 :=
    le_antisymm upper (full.trans (Submodule.finrank_mono (Submodule.span_le.mpr cover)))
  have d : G.ncard = 12 := by
    rw [Set.image_eq_range,finrank_span_eq_card
      (show LinearIndependent K (fun i : G => a.U i.val) from ind),Set.fintypeCard_eq_ncard] at h
    exact h
  have A : Twelve a H G := ⟨rect,hn,hr,dim,fun i hi => cols _ (sub hi),d,ind⟩
  have eq : B = G := Set.Subset.antisymm (fun i hi => A.complete (cols _ hi)) sub
  rw [eq]
  exact A.one_test

end
end Length39.Three
#print axioms Length39.Three.carrier_one
