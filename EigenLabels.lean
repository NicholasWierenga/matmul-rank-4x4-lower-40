module

public import BlockedLabel

@[expose] public section

/-! A missing eigen-direction on a full-support plane has at most
two labels. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (u v : P3 K)

theorem eigen_labels [IsAlgClosed K] (R : Test K) (fr : Frame a η J R)
    (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (ind : Independent u v) (ha : finrank K (A2 a η J u v) ≤ 15)
    (om : omitted a η J u v = ∅) (p : rowPairs a η J u v)
    (c d : K) (nz : c ≠ 0 ∨ d ≠ 0) (rel : c • p.val.1 + d • p.val.2 = 0) (pn : p ≠ 0) :
    {i | word a η J (c • u+d • v) i = 0}.ncard ≤ 2 := by
  let T := c • firstPair a η J u v + d • secondPair a η J u v
  have mem (z : Pairs a η J u v) :
      T z ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    change c • betaRead a η z.val.1 + d • betaRead a η z.val.2 ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (read_into a η z.val.1))
      (Submodule.smul_mem _ _ (read_into a η z.val.2))
  have lower : 9 ≤ finrank K (Pairs a η J u v) := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have ht := hyper_dim η fr.hη
      omega
    have hb : finrank K (B0 a η) = 12 := by rw [B0,a.finrank_betaInto,Fintype.card_fin,hf]
    have lo := pair_size (B0 a η) (word a η J u) (word a η J v)
    change 2 * finrank K (B0 a η) ≤
      finrank K (A2 a η J u v) + finrank K (Pairs a η J u v) at lo
    omega
  have ex : ∃ s : V K, s ≠ 0 ∧ ∀ z, s ᵥ* T z = 0 := by
    by_cases h : p.val.1 ≠ 0
    · refine ⟨_,h,?_⟩
      intro z
      unfold T
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        vecMul_add,vecMul_smul,vecMul_smul,p.property,
        ← smul_vecMul,← smul_vecMul,← add_vecMul,rel,zero_vecMul]
    have n : p.val.2 ≠ 0 := fun e => pn (Subtype.ext (Prod.ext (not_not.mp h) e))
    refine ⟨_,n,?_⟩
    intro z
    unfold T
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      vecMul_add,vecMul_smul,vecMul_smul,← p.property,
      ← smul_vecMul,← smul_vecMul,← add_vecMul,rel,zero_vecMul]
  obtain ⟨s,sn,kill⟩ := ex
  apply Square39.row_count a hn hr.le _ (Submodule.span K {s}) (finrank_span_singleton sn)
  intro i hi
  apply blocked_label _ _ _ R fr i s sn
  intro x y hx hy
  let _ : AddCommGroup (Pairs a η J u v) := Submodule.addCommGroup
    (R:=K) (M:=↥(B0 a η) × ↥(B0 a η)) _
  obtain ⟨z,hz⟩ := block_fill (Z:=↥(Pairs a η J u v)) η fr.hη T
    (pair_inj _ _ _ _ _ R fr ind c d nz) mem s sn kill lower x y hx hy
  rw [← hz]
  let r := word a η J u i
  let t := word a η J v i
  let A := a.toCoefficients.beta (firstPair a η J u v z) i
  let B := a.toCoefficients.beta (secondPair a η J u v z) i
  have cross : t*A = r*B := congrFun (pair_relation a η J u v z) i
  have zero : c*r+d*t = 0 := by
    change word a η J (c • u+d • v) i = 0 at hi
    rwa [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hi
  simp only [T,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul]
  change c*A+d*B = 0
  by_cases rn : r ≠ 0
  · apply mul_left_cancel₀ rn
    rw [mul_zero]
    linear_combination A * zero - d * cross
  have tn : t ≠ 0 := by
    intro h
    have mem : i ∈ omitted a η J u v := ⟨not_not.mp rn,h⟩
    rw [om] at mem
    exact mem
  apply mul_left_cancel₀ tn
  rw [mul_zero]
  linear_combination B * zero + c * cross

end
end Five39
