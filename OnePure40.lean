module

public import OneRead40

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

theorem match_erased (θ : V K) (u : P3 K) (i : I) (hi : i ∈ P.erase) (j : I) (hj : j ∈ P.erase) :
    a.toCoefficients.alpha (vecMulVec θ (u ᵥ* P.J)) i =
      a.toCoefficients.alpha (vecMulVec θ (u ᵥ* P.J)) j := by
  by_cases e : a.U i = a.U j
  · change trace (a.U i * _) = trace (a.U j * _)
    rw [e]
  have pn : pts a η i ≠ 0 := by
    intro h
    apply P.weight_ne i hi
    rw [words_apply,h,dotProduct_zero]
  have ui := P.same.columns hi hj
  have deps := P.A.data.win.prep.hdir i j (by intro l r;rw [ui,mul_comm])
  have pair := common_columns _ _ η _ pn rfl ui.symm e deps
  have zero (r : I) (sub : (a.U r).transpose ∈ matricesInto (S:=Fin 4)
      (Submodule.span K {pts a η i})) :
      a.toCoefficients.alpha (vecMulVec θ (u ᵥ* P.J)) r = 0 := by
    have hit := (mem_matricesInto _ _).mp sub ⟨θ,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose] at hit
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hit
    have off : (u ᵥ* P.J) ⬝ᵥ pts a η i = 0 :=
      (words_apply _ _ _ _).symm.trans (hi u)
    change trace (a.U r * vecMulVec θ (u ᵥ* P.J)) = 0
    rw [mul_vecMulVec,trace_vecMulVec,← ht,dotProduct_comm,dotProduct_smul,off,smul_zero]
  exact (zero i pair.1).trans (zero j pair.2).symm

theorem clear_erased (θ : V K) (u : P3 K) :
    ∃ c : K, ∀ i ∈ P.erase, a.toCoefficients.alpha
      (vecMulVec θ (u ᵥ* P.J) - c • vecMulVec η P.t) i = 0 := by
  rcases P.erase.eq_empty_or_nonempty with empty | ⟨i,hi⟩
  · exact ⟨0,fun j hj => (Set.notMem_empty _ (empty ▸ hj)).elim⟩
  refine ⟨a.toCoefficients.alpha (vecMulVec θ (u ᵥ* P.J)) i / words a η P.t i,?_⟩
  intro j hj
  rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    P.match_erased θ u j hj i hi]
  change _ - _ / words a η P.t i * words a η P.t j = 0
  rw [← P.same i hi j hj _ (words_mem _ _ P.t),div_mul_cancel₀ _ (P.weight_ne i hi),sub_self]

theorem pure_lift [Infinite K] (θ : V K) (w : P.coeff) (u : P3 K) :
    ∃ x, ∀ h : Second.F η, P.read x h = (h.val ⬝ᵥ θ) • P.family w u := by
  obtain ⟨c,zero⟩ := P.clear_erased θ u
  let X := vecMulVec θ (u ᵥ* P.J) - c • vecMulVec η P.t
  let x := P.cut (a.toCoefficients.alpha X) * w.val
  have eq (v : P3 K) : P.m v * P.pad x =
      a.toCoefficients.alpha X * a.toCoefficients.gamma (P.matrix w v) := by
    funext i
    rw [Pi.mul_apply,Pi.mul_apply]
    by_cases hi : i ∈ P.erase
    · rw [show P.m v i = 0 from hi v,show a.toCoefficients.alpha X i = 0 from zero i hi,zero_mul,zero_mul]
    rw [P.pad_on x i hi,P.test_label w v i hi]
    exact mul_left_comm _ _ _
  refine ⟨x,?_⟩
  intro h
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro v
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,P.read_row,
    eq,Second.beta_gamma,vecMul_smul,P.symmetric w u v,P.family_at,← vecMul_vecMul u P.J]
  unfold X
  rw [Matrix.sub_mul, Matrix.smul_mul, vecMulVec_mul,vecMulVec_mul,vecMul_sub,vecMul_smul,
    vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_comm h.val η,
    show η ⬝ᵥ h.val = 0 from h.property,zero_smul,smul_zero,sub_zero]

theorem pure_span [Infinite K] (θ : V K) (C : Chart K) (hc : C ∈ P.B) :
    ∃ x, ∀ h : Second.F η, P.read x h = (h.val ⬝ᵥ θ) • C := by
  induction hc using Submodule.span_induction with
  | mem C h =>
    obtain ⟨w,u,rfl⟩ := h
    exact P.pure_lift θ w u
  | zero => exact ⟨0,fun h => by rw [map_zero,LinearMap.zero_apply,smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨q,hq⟩ := hx
    obtain ⟨r,hr⟩ := hy
    exact ⟨q+r,fun h => by rw [map_add,LinearMap.add_apply,hq,hr,smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨q,hq⟩ := hx
    exact ⟨c • q,fun h => by rw [map_smul,LinearMap.smul_apply,hq,smul_comm]⟩

theorem pure [Infinite K] (Q : Second.F η →ₗ[K] Chart K) (hb : ∀ h, Q h ∈ P.B) : Q ∈ P.W := by
  obtain ⟨T,hT⟩ := (Q.codRestrict P.B hb).exists_extend
  choose x hx using fun i : Fin 4 => P.pure_span (Pi.single i 1)
    (T (Pi.single i 1)).val (T (Pi.single i 1)).property
  refine ⟨∑ i, x i, ?_⟩
  apply LinearMap.ext
  intro h
  rw [map_sum,LinearMap.sum_apply]
  simp_rw [hx,dotProduct_single,mul_one]
  have val : ∑ i, h.val i • Pi.single i (1:K) = h.val := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  have eb : T h.val = Q.codRestrict P.B hb h := DFunLike.congr_fun hT h
  change _ = (Q.codRestrict P.B hb h).val
  rw [← eb]
  conv_rhs => rw [← val,map_sum]
  simp

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.pure
