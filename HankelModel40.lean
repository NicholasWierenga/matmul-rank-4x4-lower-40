module

public import HankelSpace40
public import FormRelations40

@[expose] public section

/-! The six anti-diagonals of a three-by-four Hankel matrix give
quintic moments. Its symmetric prolongations have eight moments,
which annihilate all quadratic multiples of the quintic kernel. -/
namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
open Length39.Small.Forms
noncomputable section
variable {K : Type*} [Field K]
variable {B : Submodule K (Chart K)} {d e : RowMap K} (blk : Blocks d e)

namespace Model

def basisX (n : ℕ) (i : Fin (n+1)) : H K n :=
  ⟨X^i.val,hom.mpr (by rw [natDegree_X_pow];omega)⟩

theorem basis_coeff {n : ℕ} (i : Fin (n+1)) :
    degreeLTEquiv K (n+1) (basisX n i) = Pi.single i 1 := by
  funext j
  change ((X : K[X])^i.val).coeff j.val = _
  simp only [coeff_X_pow,Pi.single_apply,Fin.val_inj]

theorem expandX {n : ℕ} (u : H K n) :
    u = ∑ i : Fin (n+1), u.val.coeff i.val • basisX n i := by
  apply (degreeLTEquiv K (n+1)).injective
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,map_smul,basis_coeff,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

section
variable {Z : Type*} [AddCommGroup Z] [Module K Z]

def series {n : ℕ} (a : Fin n → Z) : K[X] →ₗ[K] Z :=
  ∑ i : Fin n, (lcoeff K i.val).smulRight (a i)

theorem series_X {n : ℕ} (a : Fin n → Z) (i : Fin n) :
    series (K:=K) a (X^i.val) = a i := by
  simp [series,LinearMap.sum_apply,coeff_X_pow,Fin.val_inj,ite_smul]

theorem onto_dual [FiniteDimensional K Z] {n : ℕ} (F : K[X] →ₗ[K] Dual K Z)
    (sep : ∀ z, (∀ i : Fin (n+1), F (X^i.val) z = 0) → z = 0) :
    Function.Surjective (F.domRestrict (H K n)) := by
  let W := (F.domRestrict (H K n)).range
  have bot : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    apply sep z
    intro i
    exact (Submodule.mem_dualCoannihilator z).mp hz _ ⟨basisX n i,rfl⟩
  apply LinearMap.range_eq_top.mp
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),bot,Submodule.dualAnnihilator_bot]

end

def row : H K 2 ≃ₗ[K] P3 K :=
  (degreeLTEquiv K 3).trans (((dotProductEquiv K (Fin 3)).trans
    blk.P.symm.dualMap).trans (dotProductEquiv K (Fin 3)).symm)

def col : H K 3 ≃ₗ[K] Dual K (V K) :=
  (degreeLTEquiv K 4).trans ((dotProductEquiv K (Fin 4)).trans blk.C.symm.dualMap)

theorem row_mono (i : Fin 3) : row blk (basisX 2 i) = blk.test i := by
  apply (dotProductEquiv K (Fin 3)).injective
  apply LinearMap.ext
  intro v
  change row blk (basisX 2 i) ⬝ᵥ v = blk.test i ⬝ᵥ v
  rw [blk.test_read]
  unfold row
  simp only [LinearEquiv.trans_apply,basis_coeff]
  change (dotProductEquiv K (Fin 3)) ((dotProductEquiv K (Fin 3)).symm _) v = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.dualMap_apply]
  change Pi.single i 1 ⬝ᵥ blk.P.symm v = _
  rw [single_dotProduct,one_mul]

theorem col_mono (j : Fin 4) (v : V K) :
    col blk (basisX 3 j) v = blk.C.symm v j := by
  unfold col
  simp only [LinearEquiv.trans_apply,basis_coeff,LinearEquiv.dualMap_apply]
  change Pi.single j 1 ⬝ᵥ blk.C.symm v = _
  rw [single_dotProduct,one_mul]

def six (B : Submodule K (Chart K)) (i : Fin 6) : Dual K B :=
  (LinearMap.proj i).comp (blk.samples.domRestrict B)

def quintic (B : Submodule K (Chart K)) : K[X] →ₗ[K] Dual K B := series (six blk B)

theorem quintic_X (i : Fin 6) (C : B) :
    quintic blk B (X^i.val) C = blk.samples C.val i := by
  rw [quintic,series_X]
  rfl

variable (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C)

include reg in
theorem product_basis (i : Fin 3) (j : Fin 4) (C : B) :
    quintic blk B ((basisX 2 i).val * (basisX 3 j).val) C =
      col blk (basisX 3 j) (row blk (basisX 2 i) ᵥ* C.val) := by
  rw [row_mono,col_mono]
  change quintic blk B (X^i.val * X^j.val) C = blk.data C.val i j
  rw [← pow_add,blk.reads _ (reg _ C.property)]
  exact quintic_X blk ⟨i.val+j.val,by omega⟩ C

include reg in
theorem product (u : H K 2) (v : H K 3) (C : B) :
    quintic blk B (u.val * v.val) C = col blk v (row blk u ᵥ* C.val) := by
  rw [expandX u,expandX v]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    sum_vecMul,smul_vecMul,product_basis blk reg,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]

include reg in
theorem quintic_onto : Function.Surjective ((quintic blk B).domRestrict (H K 5)) := by
  apply onto_dual
  intro C h
  apply Subtype.ext
  apply blk.sample_ext C.val 0 (reg _ C.property) (reg _ B.zero_mem)
  rw [map_zero]
  funext i
  exact (quintic_X blk i C).symm.trans (h i)

def slice (u : P3 K) : prol B →ₗ[K] B where
  toFun Y := ⟨Y.val u,Y.property.1 u⟩
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def moment (B : Submodule K (Chart K)) (i : Fin 3) (j : Fin 6) : Dual K (prol B) :=
  (six blk B j).comp (slice (blk.test i))

include reg in
theorem swap (i j : Fin 3) (k : Fin 4) :
    moment blk B i ⟨j.val+k.val,by omega⟩ = moment blk B j ⟨i.val+k.val,by omega⟩ := by
  apply LinearMap.ext
  intro Y
  change blk.samples (Y.val (blk.test i)) ⟨j.val+k.val,by omega⟩ =
    blk.samples (Y.val (blk.test j)) ⟨i.val+k.val,by omega⟩
  rw [← blk.reads _ (reg _ (Y.property.1 _)) j k,
      ← blk.reads _ (reg _ (Y.property.1 _)) i k]
  unfold Blocks.data
  rw [Y.property.2 (blk.test i) (blk.test j)]

def eight (B : Submodule K (Chart K)) : Fin 8 → Dual K (prol B) :=
  ![moment blk B 0 0,moment blk B 0 1,moment blk B 0 2,moment blk B 0 3,
    moment blk B 0 4,moment blk B 0 5,moment blk B 1 5,moment blk B 2 5]

include reg in
theorem reads_eight (i : Fin 3) (j : Fin 6) :
    moment blk B i j = eight blk B ⟨i.val+j.val,by omega⟩ := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact swap blk reg 1 0 0
  · exact swap blk reg 1 0 1
  · exact swap blk reg 1 0 2
  · exact swap blk reg 1 0 3
  · exact (swap blk reg 1 2 2).trans (swap blk reg 2 0 3)
  · rfl
  · exact swap blk reg 2 0 0
  · exact swap blk reg 2 0 1
  · exact swap blk reg 2 0 2
  · exact swap blk reg 2 0 3
  · exact swap blk reg 2 1 3
  · rfl

def seventh (B : Submodule K (Chart K)) : K[X] →ₗ[K] Dual K (prol B) :=
  series (eight blk B)

include reg in
theorem seventh_X (i : Fin 3) (j : Fin 6) (Y : prol B) :
    seventh blk B (X^i.val * X^j.val) Y =
      quintic blk B (X^j.val) (slice (blk.test i) Y) := by
  let k : Fin 8 := ⟨i.val+j.val,by omega⟩
  rw [seventh,← pow_add,series_X (eight blk B) k,← reads_eight blk reg i j,quintic_X]
  rfl

include reg in
theorem seventh_shift (i : Fin 3) (q : H K 5) (Y : prol B) :
    seventh blk B (X^i.val * q.val) Y = quintic blk B q.val (slice (blk.test i) Y) := by
  rw [expandX q]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.mul_sum,mul_smul_comm,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : K => q.val.coeff j.val • z) (seventh_X blk reg i j Y)

include reg in
theorem seventh_onto : Function.Surjective ((seventh blk B).domRestrict (H K 7)) := by
  refine onto_dual (K:=K) (n:=7) (Z:=↥(prol B)) (seventh blk B) ?_
  intro Y h
  have kill (i : Fin 3) : Y.val (blk.test i) = 0 := by
    apply blk.sample_ext _ _ (reg _ (Y.property.1 _)) (reg _ B.zero_mem)
    rw [map_zero]
    funext j
    change moment blk B i j Y = 0
    let k : Fin 8 := ⟨i.val+j.val,by omega⟩
    rw [reads_eight blk reg]
    have hk := h k
    rw [seventh,series_X] at hk
    exact hk
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  change Y.val u = 0
  apply blk.test_ext
  intro i
  rw [Y.property.2,kill,vecMul_zero,vecMul_zero]

include reg in
theorem annihilates (u : K[X]) (hu : u ∈ H K 2)
    (q : K[X]) (hq : q ∈ H K 5) (z : quintic blk B q = 0) :
    seventh blk B (u*q) = 0 := by
  let p : H K 2 := ⟨u,hu⟩
  change seventh blk B (p.val*q) = 0
  rw [expandX p]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_mul,
    smul_mul_assoc,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro i _
  have h : seventh blk B ((basisX 2 i).val*q) = 0 := by
    apply LinearMap.ext
    intro Y
    have t := seventh_shift blk reg i ⟨q,hq⟩ Y
    change _ = quintic blk B q _ at t
    rw [z,LinearMap.zero_apply] at t
    exact t
  rw [h,smul_zero]

include reg in
theorem bound (big : 3 ≤ finrank K (prol B)) :
    finrank K (H K 2 * (H K 5 ⊓ (quintic blk B).ker : Submodule K K[X])) ≤ 5 := by
  let F := (seventh blk B).domRestrict (H K 7)
  have sub : H K 2 * (H K 5 ⊓ (quintic blk B).ker : Submodule K K[X]) ≤
      F.ker.map (H K 7).subtype := by
    apply Submodule.mul_le.mpr
    intro u hu q hq
    have hit : u*q ∈ H K (2+5) :=
      Length39.Small.Forms.mul (n:=2) (m:=5) hu hq.1
    refine ⟨⟨u*q,hit⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    change seventh blk B (u*q) = 0
    exact annihilates blk reg u hu q hq.1 (LinearMap.mem_ker.mp hq.2)
  have low := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at low
  have rank := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(H K 7)) (V₂:=Dual K (prol B)) F
  have onto : F.range = ⊤ := LinearMap.range_eq_top.mpr (seventh_onto blk reg)
  rw [onto,finrank_top,Subspace.dual_finrank_eq (K:=K) (V:=↥(prol B)),dim] at rank
  exact low.trans (by omega)

end Model

theorem simple_model (blk : Blocks d e) (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C) :
    ∃ (φ : H K 2 ≃ₗ[K] P3 K) (ψ : H K 3 ≃ₗ[K] Module.Dual K (V K))
      (l : K[X] →ₗ[K] Module.Dual K B),
      (∀ (u : H K 2) (v : H K 3) (C : B), l (u.val*v.val) C = ψ v (φ u ᵥ* C.val)) ∧
      Function.Surjective (l.domRestrict (H K 5)) :=
  ⟨Model.row blk,Model.col blk,Model.quintic blk B,Model.product blk reg,Model.quintic_onto blk reg⟩

theorem model (blk : Blocks d e) (reg : ∀ C ∈ B, Blocks.regular (d:=d) (e:=e) C)
    (big : 3 ≤ finrank K (prol B)) :
    ∃ (φ : H K 2 ≃ₗ[K] P3 K) (ψ : H K 3 ≃ₗ[K] Module.Dual K (V K))
      (l : K[X] →ₗ[K] Module.Dual K B),
      (∀ (u : H K 2) (v : H K 3) (C : B), l (u.val*v.val) C = ψ v (φ u ᵥ* C.val)) ∧
      Function.Surjective (l.domRestrict (H K 5)) ∧
      finrank K (H K 2 * (H K 5 ⊓ l.ker : Submodule K K[X])) ≤ 5 :=
  ⟨Model.row blk,Model.col blk,Model.quintic blk B,Model.product blk reg,
    Model.quintic_onto blk reg,Model.bound blk reg big⟩

end
end Length39.Hankel

#print axioms Length39.Hankel.simple_model
#print axioms Length39.Hankel.model

