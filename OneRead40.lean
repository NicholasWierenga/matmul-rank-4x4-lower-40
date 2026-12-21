module

public import OneHankel40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

namespace Pencil
variable (P : Pencil a η S)

def read : P.Cut →ₗ[K] Second.F η →ₗ[K] Chart K :=
  ((mulLeftLinearMap (Fin 4) K P.J).compRight K).comp ((Second.measure a η).comp P.pad)

abbrev W := P.read.range
def test (u : P3 K) : P.Cut →ₗ[K] Second.F η →ₗ[K] V K := ((Rank38.rowEval u).compRight K).comp P.read

theorem read_row (x : P.Cut) (h : Second.F η) (u : P3 K) :
    u ᵥ* P.read x h = h.val ᵥ* Second.betaOut a (P.m u * P.pad x) := by
  change u ᵥ* (P.J * Second.measure a η (P.pad x) h) = _
  rw [← vecMul_vecMul, Second.row]
  rfl

theorem test_val (u : P3 K) (x : P.Cut) (h : Second.F η) (z : V K) :
    P.test u x h ⬝ᵥ z =
      ((P.mult u * (P.cut (a.toCoefficients.beta (vecMulVec z h.val)))) ⬝ᵥ x) := by
  change (u ᵥ* P.read x h) ⬝ᵥ z = _
  rw [P.read_row,Second.betaOut,Fintype.linearCombination_apply,vecMul_sum,sum_dotProduct,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ P.erase)]
  have drop : ∑ i : P.erase, (h.val ᵥ* ((P.m u * P.pad x) i.val • a.V i)) ⬝ᵥ z = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.mul_apply,P.pad_off _ _ i.property,mul_zero,zero_smul,vecMul_zero,zero_dotProduct]
  rw [drop,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [vecMul_smul,smul_dotProduct,Pi.mul_apply,P.pad_on _ _ i.property,smul_eq_mul]
  change (P.m u i.val * x i) * _ = (P.m u i.val * trace (a.V i * vecMulVec z h.val)) * x i
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ h.val,← dotProduct_mulVec]
  ring

theorem test_zero (u : P3 K) (x : P.Cut) :
    P.test u x = 0 ↔ ∀ b ∈ P.base, (P.mult u * b) ⬝ᵥ x = 0 := by
  constructor
  · rintro hx _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
    let r : Fin 4 → V K := fun i : Fin 4 => Pi.single i (1:K)
    have sum : B = ∑ i, vecMulVec (r i) (r i ᵥ* B) := by
      ext i j
      simp [Matrix.sum_apply,r,vecMulVec,Pi.single_apply]
    rw [sum,map_sum,map_sum,Finset.mul_sum,sum_dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    let h : Second.F η := ⟨_,(mem_matricesInto _ _).mp hB ⟨r i,rfl⟩⟩
    exact (P.test_val u x h (r i)).symm.trans (by rw [hx,LinearMap.zero_apply,zero_dotProduct])
  intro zero
  apply LinearMap.ext
  intro h
  apply dotProduct_eq_zero_iff.mp
  intro z
  rw [P.test_val]
  apply zero
  refine ⟨_,⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩,rfl⟩
  rintro _ ⟨v,rfl⟩
  rw [vecMulLinear_apply,vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ h.property

theorem read_zero : P.read.ker = coordinateOrthogonal (P.inputs * P.base) := by
  ext x
  constructor
  · intro hx z hz
    change z ⬝ᵥ x = 0
    refine Submodule.mul_induction_on (C:=fun z => z ⬝ᵥ x = 0) hz ?_ ?_
    · rintro _ ⟨u,rfl⟩ b hb
      apply (P.test_zero u x).mp _ b hb
      change (Rank38.rowEval u).comp (P.read x) = 0
      rw [LinearMap.mem_ker.mp hx,LinearMap.comp_zero]
    intro z t hz ht
    rw [add_dotProduct,hz,ht,add_zero]
  intro hx
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro h
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,LinearMap.zero_apply,map_zero]
  apply LinearMap.ext
  intro u
  have he := (P.test_zero u x).mpr (fun _ hy => hx _ (Submodule.mul_mem_mul ⟨u,rfl⟩ hy))
  exact DFunLike.congr_fun he h

theorem price_eq : finrank K P.W = P.price := by
  have h := P.read.finrank_range_add_finrank_ker
  have le := (P.inputs * P.base).finrank_le
  rw [Module.finrank_pi] at le
  rw [P.read_zero,finrank_coordinateOrthogonal,Module.finrank_pi] at h
  have eq : finrank K (P.inputs * P.base) = P.price := P.product_dim _
  exact (show ∀ n t m : ℕ, n+(m-t)=m → t ≤ m → n=t by omega) _ _ _ h le |>.trans eq

theorem onto (u : P3 K) (un : u ≠ 0) (Z : Second.F η →ₗ[K] V K) :
    ∃ Q ∈ P.W, (Rank38.rowEval u).comp Q = Z := by
  let M := (LinearMap.mulLeft K (P.mult u)).comp P.cut.toLinearMap
  have inj : Function.Injective (M.domRestrict (B0 a η)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    have zero : P.m u * b.val = 0 := P.cut_off _ (by
      intro i hi
      rw [Pi.mul_apply,show P.m u i = 0 from hi u,zero_mul]) hb
    have n : P.m u ≠ 0 := fun h => un (word_injective a η P.J P.A.data.win.prep.hη
      (rows_inj _ _ P.right) (h.trans (map_zero _).symm))
    exact Subtype.ext ((P.A.data.win.prep.hnz _ (M_sub _ _ _ ⟨u,rfl⟩) _ b.property zero).resolve_left n)
  have ker : (P.test u).ker = coordinateOrthogonal (M.domRestrict (B0 a η)).range := by
    ext x
    rw [LinearMap.mem_ker,P.test_zero]
    constructor
    · rintro g _ ⟨b,rfl⟩
      exact g _ ⟨_,b.property,rfl⟩
    rintro h _ ⟨b,hb,rfl⟩
    exact h _ ⟨⟨b,hb⟩,rfl⟩
  have eq := (P.test u).finrank_range_add_finrank_ker
  rw [ker,finrank_coordinateOrthogonal,LinearMap.finrank_range_of_inj inj,
    b_dim a η P.A.data.win.prep.hη,Module.finrank_pi] at eq
  have sz := (M.domRestrict (B0 a η)).range.finrank_le
  rw [LinearMap.finrank_range_of_inj inj,b_dim a η P.A.data.win.prep.hη,Module.finrank_pi] at sz
  have top : (P.test u).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_linearMap,show finrank K (Second.F η) = 3 from Nat.add_right_cancel
      (hyper_dim _ P.A.data.win.prep.hη),show finrank K (V K) = 4 by simp [V]]
    omega
  obtain ⟨x,hx⟩ := LinearMap.range_eq_top.mp top Z
  exact ⟨_,⟨x,rfl⟩,hx⟩

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.onto
