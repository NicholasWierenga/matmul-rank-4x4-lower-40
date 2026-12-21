module

public import CrossedRect
public import TwoCodes

@[expose] public section

/-! Two evaluations of the same middle coefficients share at least
eight dimensions. A finite set of linear exclusions preserves
pairwise independence of the coordinate functionals. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)


abbrev rectB := a.toCoefficients.betaInto (coordinateHyperplane η)
abbrev sharedB := rectB a η ⊓ rectB a θ

theorem rectB_size (hη : η ≠ 0) : finrank K (rectB a η) = 12 := by
  have hF : finrank K (coordinateHyperplane η) = 3 := by
    have ht := hyper_dim η hη
    omega
  rw [rectB,a.finrank_betaInto,Fintype.card_fin,hF]

theorem common_dim (hη : η ≠ 0) (hθ : θ ≠ 0) : 8 ≤ finrank K (sharedB a η θ) := by
  have sub (y : V K) : rectB a y ≤ a.toCoefficients.beta.range := by
    rintro _ ⟨B,_,rfl⟩
    exact ⟨B,rfl⟩
  have cap := (Submodule.finrank_mono (sup_le (sub η) (sub θ))).trans
    a.toCoefficients.beta.finrank_range_le
  rw [Module.finrank_matrix,Fintype.card_fin,finrank_self] at cap
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (rectB a η) (rectB a θ)
  rw [rectB_size a η hη,rectB_size a θ hθ] at eq
  unfold sharedB
  omega

omit [Fintype I] in
theorem pair_prop (D : Submodule K (I → K)) (i j : I)
    (h : ∀ x ∈ D, x i = 0 → x j = 0) :
    ∃ c : K, ∀ x ∈ D, x j = c*x i := by
  by_cases H : ∀ x ∈ D, x i = 0
  · exact ⟨0,fun x hx => by rw [h x hx (H x hx),zero_mul]⟩
  push Not at H
  obtain ⟨x,hx,hn⟩ := H
  refine ⟨x j / x i,?_⟩
  intro y hy
  have eq := h (x i • y - y i • x) (D.sub_mem (D.smul_mem _ hy) (D.smul_mem _ hx))
    (by simp [mul_comm])
  change x i*y j - y i*x j = 0 at eq
  apply mul_left_cancel₀ hn
  rw [sub_eq_zero.mp eq,← mul_assoc,mul_div_cancel₀ _ hn,mul_comm]

def twoColumns (i j : I) (x : V K) : Submodule K (V K) :=
  Submodule.span K {a.V i *ᵥ x} ⊔ Submodule.span K {a.V j *ᵥ x}

def initialSafe : Prop :=
  ∀ (i j : I) (k : Fin 4), η ∉ twoColumns a i j (Pi.single k 1)

def nextSafe : Prop := ∀ (i j : I) (k : Fin 4),
  θ ∉ twoColumns a i j (Pi.single k 1) ⊔ Submodule.span K {η}

def separateMiddle : Prop :=
  ∀ i j : I, i ≠ j → ∀ c : K, a.V j ≠ c • a.V i

theorem test_rect (x y : V K) (hy : y ⬝ᵥ η = 0) :
    a.toCoefficients.beta (vecMulVec x y) ∈ rectB a η := by
  refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
  rintro _ ⟨z,rfl⟩
  rw [vecMulLinear_apply,vecMul_vecMulVec]
  exact Submodule.smul_mem _ _ (show y ∈ coordinateHyperplane η by
    change η ⬝ᵥ y = 0
    rw [dotProduct_comm,hy])

omit [Fintype I] in
theorem transverse (L : Submodule K (V K)) (hη : η ∉ L)
    (hθ : θ ∉ L ⊔ Submodule.span K {η}) (x : V K) (hx : x ∈ L)
    (hy : x ∈ Submodule.span K {η} ⊔ Submodule.span K {θ}) : x = 0 := by
  obtain ⟨_,ha,_,hb,e⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have hd : d = 0 := by
    by_contra hn
    apply hθ
    apply (Submodule.smul_mem_iff _ hn).mp
    rw [eq_sub_of_add_eq' e]
    exact Submodule.sub_mem _ (show x ∈ _ from Submodule.mem_sup_left hx)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton η))))
  rw [hd,zero_smul,add_zero] at e
  have hc : c = 0 := by
    by_contra hn
    exact hη ((L.smul_mem_iff hn).mp (by rw [e]; exact hx))
  rw [← e,hc,zero_smul]

theorem common_separation (hη : initialSafe a η) (hθ : nextSafe a η θ)
    (sep : separateMiddle a) : distinguishes (sharedB a η θ) := by
  intro i j hij
  by_contra! h
  obtain ⟨c,hc⟩ := pair_prop (sharedB a η θ) i j h
  apply sep i j hij c
  have col (k : Fin 4) : a.V j *ᵥ Pi.single k 1 - c • (a.V i *ᵥ Pi.single k 1) = 0 := by
    let x : V K := Pi.single k (1 : K)
    apply transverse η θ (twoColumns a i j x) (hη i j k) (hθ i j k)
    · exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))))
    · rw [← coordinateOrthogonal_involutive (Submodule.span K {η} ⊔ Submodule.span K {θ})]
      intro y hy
      have h1 : y ⬝ᵥ η = 0 := by
        rw [dotProduct_comm]
        exact hy _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
      have h2 : y ⬝ᵥ θ = 0 := by
        rw [dotProduct_comm]
        exact hy _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      have test := hc (a.toCoefficients.beta (vecMulVec x y))
        ⟨test_rect a η x y h1,test_rect a θ x y h2⟩
      change trace (a.V j * vecMulVec x y) = c * trace (a.V i * vecMulVec x y) at test
      rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec] at test
      change y ⬝ᵥ (a.V j *ᵥ x - c • (a.V i *ᵥ x)) = 0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_comm y,dotProduct_comm y]
      exact sub_eq_zero.mpr test
  ext r k
  simpa using congrFun (sub_eq_zero.mp (col k)) r

end
end Rank39
