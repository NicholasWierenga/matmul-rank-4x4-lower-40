module

public import OnePure40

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

abbrev Coefs := P.erase → K
def side : P.Coefs →ₗ[K] M4 K := Fintype.linearCombination K (fun i : P.erase => a.V i.val)
abbrev r := finrank K P.side.range
def gate : P.Coefs →ₗ[K] Second.F η →ₗ[K] V K :=
  ((vecMulBilin K K).flip.compl₂ (Second.F η).subtype).comp P.side
abbrev footprint := P.gate.range

def step : P.coeff →ₗ[K] P.Cut :=
  (LinearMap.mulLeft K (P.cut (words a η P.t))).comp P.coeff.subtype
abbrev delta := P.outputs.mkQ.comp P.step
abbrev j := finrank K P.delta.ker
abbrev residue := P.read.comp P.step
abbrev ℓ := finrank K P.residue.range
def weightMap : M4 K →ₗ[K] P.Coefs :=
  LinearMap.pi fun i : P.erase =>
    words a η P.t i.val • (LinearMap.proj i.val).comp a.toCoefficients.gamma
def missing : P.coeff →ₗ[K] P3 K →ₗ[K] P.Coefs := (P.weightMap.compRight K).comp P.matrix

theorem side_le : finrank K P.footprint ≤ P.r := by
  rw [footprint,gate,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem r_sum : P.r + finrank K P.side.ker = P.k := by
  have h := P.side.finrank_range_add_finrank_ker
  rw [show finrank K P.Coefs = P.k from (Module.finrank_pi K).trans (Set.fintypeCard_eq_ncard _)] at h
  exact h

theorem r_pos (large : 1 ≤ P.k) : 1 ≤ P.r := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show P.erase.ncard ≠ 0 from Nat.ne_of_gt large)
  apply Submodule.one_le_finrank_iff.mpr
  apply P.side.range.ne_bot_iff.mpr
  refine ⟨a.V i,?_,(P.A.data.win.prep.hn i).2.1⟩
  refine ⟨Pi.single (⟨i,hi⟩ : P.erase) 1,?_⟩
  rw [side,Fintype.linearCombination_apply]
  simp [Pi.single_apply]

theorem weighted (w : P.coeff) (u : P3 K) :
    P.side (P.missing w u) =
      ∑ i : P.erase, (words a η P.t i.val * a.toCoefficients.gamma (P.matrix w u) i.val) • a.V i.val := by
  rw [side,Fintype.linearCombination_apply]
  rfl

theorem split_sum [Infinite K] (w : P.coeff) (u : P3 K) :
    P.side (P.missing w u) + Second.betaOut a (P.m u * P.pad (P.step w)) =
      vecMulVec η P.t * P.matrix w u := by
  rw [P.weighted,← Second.beta_gamma a]
  rw [Second.betaOut,Fintype.linearCombination_apply,Fintype.linearCombination_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ P.erase)
      (fun i => (a.toCoefficients.alpha (vecMulVec η P.t) * a.toCoefficients.gamma (P.matrix w u)) i • a.V i)]
  apply congrArg₂ (· + ·) rfl
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ P.erase)]
  have zero : ∑ i : P.erase, (P.m u * P.pad (P.step w)) i.val • a.V i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.mul_apply,P.pad_off _ _ i.property,mul_zero,zero_smul]
  rw [zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply,P.pad_on _ _ i.property,Pi.mul_apply,P.test_label w u i i.property]
  exact congrArg (· • a.V i.val) (mul_left_comm _ _ _)

theorem residual_row [Infinite K] (Q : Second.F η →ₗ[K] Chart K) (hQ : Q ∈ P.residue.range)
    (u : P3 K) : (Rank38.rowEval u).comp Q ∈ P.footprint := by
  obtain ⟨w,rfl⟩ := hQ
  refine ⟨-P.missing w u,?_⟩
  apply LinearMap.ext
  intro h
  change h.val ᵥ* P.side (-P.missing w u) = u ᵥ* P.read (P.step w) h
  rw [P.read_row,map_neg,vecMul_neg]
  apply neg_eq_of_add_eq_zero_left
  rw [← vecMul_add,add_comm,P.split_sum,vecMulVec_mul,vecMul_vecMulVec,dotProduct_comm h.val η,
    show η ⬝ᵥ h.val = 0 from h.property,zero_smul]

theorem outputs_silent : P.outputs ≤ P.read.ker := by
  rw [P.read_zero]
  intro x hx
  apply Submodule.mem_orthogonalBilin.mpr
  intro z hz
  change z ⬝ᵥ x = 0
  refine Submodule.mul_induction_on (C:=fun z => z ⬝ᵥ x = 0) hz ?_ ?_
  · intro m hm b hb
    have e : (m*x) ⬝ᵥ b = 0 := P.orth hb _ (Submodule.mul_mem_mul hm hx)
    simpa only [dotProduct,Pi.mul_apply,mul_right_comm] using e
  intro z t h g
  rw [add_dotProduct,h,g,add_zero]

theorem compare [Infinite K] : P.price + P.d + P.k ≤ 23 + P.ℓ + P.j := by
  have sub : P.residue.ker.map P.delta ≤ P.read.ker.map P.outputs.mkQ := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨P.step w,hw,rfl⟩
  have upper := Submodule.finrank_mono sub
  have ker := Submodule.finrank_mono (show P.residue.ker ⊓ P.delta.ker ≤ P.delta.ker from inf_le_right)
  have out : finrank K P.outputs = 16 :=
    (LinearMap.finrank_range_of_inj P.tests_inj).trans (by simp [Module.finrank_matrix])
  have h := count_kernel P.outputs.mkQ P.read.ker
  rw [Submodule.ker_mkQ,inf_eq_right.mpr P.outputs_silent,out] at h
  have c := count_kernel P.delta P.residue.ker
  have code : P.k + finrank K P.Cut = 39 := by
    change P.erase.ncard + finrank K (↑P.eraseᶜ → K) = 39
    rw [finrank_pi,Set.fintypeCard_eq_ncard,Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card,P.A.data.size]
  have base : P.price + finrank K P.read.ker = finrank K P.Cut := by
    rw [← P.price_eq]; exact P.read.finrank_range_add_finrank_ker
  have key : P.ℓ + finrank K P.residue.ker = P.d :=
    P.residue.finrank_range_add_finrank_ker
  change _ ≤ P.j at ker
  omega

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.compare
