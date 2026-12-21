module

public import FormRelations40

@[expose] public section

/-! The six alternating entries of a linear map on the four
monomials assemble into three symmetric quadratic relations.
Vanishing of the relations leaves multiplication by a quadratic. -/
namespace Length39.Small.PolynomialModel
open Matrix Module MMRank Projection44 Polynomial Forms
noncomputable section
variable {K : Type*} [Field K] {E : Submodule K (M4 K)} (A : PolynomialModel E 3)

def zeros := A.L.ker ⊓ H K 8

def values (i : ℕ) : ↥(prolong E) →ₗ[K] E where
  toFun Y := ⟨Y.val (A.P.symm (mon K 4 i)), (mem_prolong.mp Y.property).1 _⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def coeff (i : ℕ) : ↥(prolong E) →ₗ[K] K[X] :=
  (H K 5).subtype.comp (A.C.symm.toLinearMap.comp (A.values i))

theorem coeff_mem (i : ℕ) (Y : prolong E) : A.coeff i Y ∈ H K 5 :=
  (A.C.symm (A.values i Y)).property

theorem coeff_read (i j : ℕ) (hi : i < 4) (Y : prolong E) :
    A.L (X^i * A.coeff j Y) =
      A.P.symm (mon K 4 i) ᵥ* Y.val (A.P.symm (mon K 4 j)) := by
  have e := A.read (A.P.symm (mon K 4 i)) (A.C.symm (A.values j Y))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,mon_val hi] at e
  exact e.symm

def skew (i j : ℕ) : ↥(prolong E) →ₗ[K] K[X] :=
  (times (X^i)).comp (A.coeff j) - (times (X^j)).comp (A.coeff i)

theorem skew_val (i j : ℕ) (Y : prolong E) :
    A.skew i j Y = X^i * A.coeff j Y - X^j * A.coeff i Y := rfl

theorem skew_mem {i j : ℕ} (hi : i < 4) (hj : j < 4) (Y : prolong E) :
    A.skew i j Y ∈ A.zeros := by
  rw [skew_val]
  constructor
  · apply LinearMap.mem_ker.mpr
    rw [map_sub,A.coeff_read _ _ hi,A.coeff_read _ _ hj,
      (mem_prolong.mp Y.property).2,sub_self]
  exact (H K 8).sub_mem
    (Forms.mul (n:=3) (m:=5) (hom.mpr (by rw [natDegree_X_pow];omega)) (A.coeff_mem _ _))
    (Forms.mul (n:=3) (m:=5) (hom.mpr (by rw [natDegree_X_pow];omega)) (A.coeff_mem _ _))

def entries : Fin 3 → Fin 3 → ↥(prolong E) →ₗ[K] K[X] :=
  ![![A.skew 2 3, -A.skew 1 3, A.skew 1 2],
    ![-A.skew 1 3, A.skew 0 3 + A.skew 1 2, -A.skew 0 2],
    ![A.skew 1 2, -A.skew 0 2, A.skew 0 1]]

def table : ↥(prolong E) →ₗ[K] Array3 K :=
  LinearMap.pi (fun i => LinearMap.pi (A.entries i))

theorem entries_mem (i j : Fin 3) (Y : prolong E) : A.entries i j Y ∈ A.zeros := by
  have h := A.skew_mem (by decide : 0 < 4) (by decide : 1 < 4) Y
  have m12 := A.skew_mem (by decide : 1 < 4) (by decide : 2 < 4) Y
  have m23 := A.skew_mem (by decide : 2 < 4) (by decide : 3 < 4) Y
  have m02 := A.zeros.neg_mem (A.skew_mem (by decide : 0 < 4) (by decide : 2 < 4) Y)
  have m13 := A.zeros.neg_mem (A.skew_mem (by decide : 1 < 4) (by decide : 3 < 4) Y)
  have m03 := A.zeros.add_mem (A.skew_mem (by decide : 0 < 4) (by decide : 3 < 4) Y) m12
  fin_cases i <;> fin_cases j
  · exact m23
  · exact m13
  · exact m12
  · exact m13
  · exact m03
  · exact m02
  · exact m12
  · exact m02
  · exact h

theorem table_rows (Y : prolong E) : Rows A.zeros (A.table Y) := by
  refine ⟨fun i j => A.entries_mem i j Y,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro i
  fin_cases i <;>
    simp [relation,table,entries,skew_val] <;> ring

theorem table_zero {Y : prolong E} (z : A.table Y = 0) (i : ℕ) (hi : i < 4) :
    A.coeff i Y = X^i * A.coeff 0 Y := by
  have e (a b : Fin 3) : A.entries a b Y = 0 := congrFun (congrFun z a) b
  have m01 : A.skew 0 1 Y = 0 := e 2 2
  have m02 : -A.skew 0 2 Y = 0 := e 1 2
  have m12 : A.skew 1 2 Y = 0 := e 2 0
  have m03 : A.skew 0 3 Y + A.skew 1 2 Y = 0 := e 1 1
  rw [m12,add_zero] at m03
  have c : A.skew 0 i Y = 0 := by
    interval_cases i
    · rw [skew_val,sub_self]
    · exact m01
    · exact neg_eq_zero.mp m02
    exact m03
  rwa [skew_val,pow_zero,one_mul,sub_eq_zero] at c

theorem table_kernel : finrank K A.table.ker ≤ 3 := by
  let B := (A.coeff 0).domRestrict A.table.ker
  have inc : B.range ≤ H K 2 := by
    rintro _ ⟨Y,rfl⟩
    apply product_degree (n:=3) (pow_ne_zero _ X_ne_zero) (natDegree_X_pow _)
    rw [show B Y = A.coeff 0 Y.val from rfl,
      ← A.table_zero (LinearMap.mem_ker.mp Y.property) 3 (by decide)]
    exact A.coeff_mem 3 _
  have inj : Function.Injective B := by
    intro Y Z e
    have hz (i : ℕ) (hi : i < 4) :
        Y.val.val (A.P.symm (mon K 4 i)) = Z.val.val (A.P.symm (mon K 4 i)) := by
      have h : A.coeff i Y.val = A.coeff i Z.val := by
        rw [A.table_zero (LinearMap.mem_ker.mp Y.property) i hi,
          A.table_zero (LinearMap.mem_ker.mp Z.property) i hi,
          show A.coeff 0 Y.val = A.coeff 0 Z.val from e]
      have eq : A.C.symm (A.values i Y.val) = A.C.symm (A.values i Z.val) := Subtype.ext h
      exact congrArg Subtype.val (A.C.symm.injective eq)
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    obtain ⟨p,rfl⟩ := A.P.symm.surjective u
    rw [mon_sum p,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,map_smul,hz _ i.isLt]
  have hi := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj inj,Forms.dim] at hi
  exact hi

theorem prolong_bound [IsAlgClosed K] [CharZero K] (win : Forms.Window A.zeros) :
    finrank K (prolong E) ≤ 6 := by
  have ker := A.table_kernel
  have hi := win.rows_three A.table.range.subtype A.table.range.subtype_injective (by
    rintro ⟨_,Y,rfl⟩
    exact A.table_rows Y)
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(prolong E)) (V₂:=Array3 K) A.table
  omega


end
end Length39.Small.PolynomialModel

#print axioms Length39.Small.PolynomialModel.prolong_bound


/-! Pass the full physical row bound to the binary polynomial model.
The projected budget forces all four moment coordinates to occur. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial Forms
noncomputable section
variable {K : Type*} [Field K] {E : Submodule K (M4 K)}
namespace PolynomialModel
variable (A : PolynomialModel E 3)

theorem zeros_cap (cap : rowCap E) (g : K[X]) (hg : g ∈ H K 3) (gn : g ≠ 0)
    (W : Submodule K K[X]) (sub : W ≤ A.zeros) (inc : W ≤ piece g 5) : finrank K W ≤ 3 := by
  let p : ↥(degreeLT K 4) := ⟨g,hg⟩
  let u := A.P.symm p
  have un : u ≠ 0 := fun z => gn (congrArg Subtype.val
    (A.P.symm.injective (z.trans (map_zero _).symm)))
  let T := (Full.rowEval u).domRestrict E
  let F := (times g).domRestrict (H K 5)
  let N := W.comap F
  have lower : finrank K W ≤ finrank K N := by
    have into : W ≤ N.map F := by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := inc hw
      exact ⟨⟨q,hq⟩,hw,rfl⟩
    exact (Submodule.finrank_mono into).trans (Submodule.finrank_map_le _ _)
  have upper : N.map A.C.toLinearMap ≤ T.ker := by
    rintro _ ⟨q,hq,rfl⟩
    change u ᵥ* (A.C q).val = 0
    rw [A.read,show u = A.P.symm p from rfl,LinearEquiv.apply_symm_apply]
    exact (sub (show F q ∈ W from hq)).1
  have hi := Submodule.finrank_mono upper
  rw [LinearEquiv.finrank_map_eq] at hi
  exact lower.trans (hi.trans (cap u un))

def target := (H K 8).map A.L

theorem row_target (C : M4 K) (hc : C ∈ E) (u : V K) : u ᵥ* C ∈ A.target := by
  obtain ⟨p,e⟩ := A.C.surjective ⟨C,hc⟩
  rw [← show (A.C p).val = C from congrArg Subtype.val e,A.read]
  exact Submodule.mem_map_of_mem (Forms.mul (n:=3) (m:=5) (A.P u).property p.property)

theorem zeros_dim (sur : finrank K A.target = 4) : finrank K A.zeros = 5 := by
  let F := A.L.domRestrict (H K 8)
  have eq : A.zeros = F.ker.map (H K 8).subtype := by
    ext p
    constructor
    · intro h
      exact ⟨⟨p,h.2⟩,h.1,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq,q.property⟩
  have d := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,Forms.dim] at d
  rw [eq,Submodule.finrank_map_subtype_eq]
  unfold target at sur
  omega

end PolynomialModel

variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {n : ℕ}

namespace Refined
variable [IsAlgClosed K] (G : Refined a η J R f n)
include G

theorem star_equal (rect : RectBound K 3 33)
    (lo : 2 ≤ finrank K (Rank344.D a η))
    (tight : finrank K (Rank344.E a η) = finrank K (Rank344.D a η)+3)
    (b : finrank K (projected a η J) = finrank K (Rank344.E a η)) :
    starImage a η J = projected a η J := by
  have big : 5 ≤ finrank K (Rank344.E a η) := by omega
  have eq : M3 a η J * Rank344.D a η = Rank344.E a η :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.mul_le.mpr fun _ hm _ hw => Submodule.mul_mem_mul (M_sub a η J hm) hw)
      (tight.le.trans (first_projected rect G.rd G.size G.max G.safe big lo))
  have inc : Rank344.E a η ≤ E3 a η J := by
    rw [← eq]
    exact Submodule.mul_le.mpr fun _ hm _ hw =>
      Submodule.mul_mem_mul hm (full_word_restricted a η J hw)
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.map_mono (show Rank344.Phys a η ≤ physical a η J from fun _ h => inc h)
  exact b.le.trans_eq (G.toGood.star_dim big).symm

theorem full_target (rect : RectBound K 3 33) (A : PolynomialModel (Rank344.Phys a η) 3)
    (three : finrank K (Rank344.D a η) = 3) (six : finrank K (Rank344.E a η) = 6)
    (b : finrank K (projected a η J) = 6)
    (low : finrank K (M3 a η J * B0 a η) ≤ 22) :
    finrank K A.target = 4 := by
  have eq := G.star_equal rect (by omega) (by omega) (by omega)
  have rows (C : Chart K) (hc : C ∈ projected a η J) (u : P3 K) : u ᵥ* C ∈ A.target := by
    rw [← eq] at hc
    obtain ⟨M,hM,rfl⟩ := hc
    change u ᵥ* (J*M) ∈ A.target
    rw [← vecMul_vecMul]
    exact A.row_target _ hM _
  have cap := product_space _ _ _ _ G.rd.core A.target rows
  have top : finrank K A.target ≤ 4 := (Submodule.finrank_le _).trans_eq (by simp [V])
  by_contra! h
  have hi : finrank K A.target ≤ 3 := by omega
  have d : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective _ _ _ G.rd.core.hη
      (rows_inj _ _ G.rd.core.hR))]
    simp [P3]
  have c := code_dim a η A.target G.rd.core.hη
  have grow := coordinate_product_growth_of_noZeroDivisors (M3 a η J) (fixedCode a η A.target)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun _ hm _ hw => G.rd.core.hnz _ (M_sub _ _ _ hm) _ (code_sub _ _ _ hw))
  omega

theorem prolong_three [CharZero K] (rect : RectBound K 3 33)
    (three : finrank K (Rank344.D a η) = 3) (six : finrank K (Rank344.E a η) = 6)
    (b : finrank K (projected a η J) = 6)
    (low : finrank K (M3 a η J * B0 a η) ≤ 22) :
    finrank K (prolong (Rank344.Phys a η)) ≤ 6 := by
  obtain ⟨A⟩ := model_of_minimal rect G.rd G.size G.max 3 (by decide) three six
  have hi := G.full_target rect A three six b low
  exact A.prolong_bound ⟨inf_le_right,A.zeros_dim hi,
    A.zeros_cap (physical_row_cap (as_prepared G.rd) G.size.le)⟩

end Refined

end
end Length39.Small

#print axioms Length39.Small.Refined.prolong_three

