module

public import ColumnMatch

@[expose] public section

/-! A rank count after regrouping indices of the rectangular
multiplication tensor. There must be many first labels whose
projective evaluation is not constant in the chosen direction. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)


def lineTest (i : I) :=
  (Submodule.span K {points a η i}).comap (a.U i).mulVecLin

def regularLines : Prop := ∀ i, θ ∈ lineTest a η i → lineTest a η i = ⊤

theorem flat_trace (i : I) (hl : lineTest a η i = ⊤) (q : Fin 4) :
    ∃ c : K, ∀ j : Fin 3, trace (a.U i * Matrix.single q j (1 : K)) = c * points a η i j := by
  have hm : Pi.single q (1 : K) ∈ lineTest a η i := by rw [hl]; trivial
  have h : a.U i *ᵥ Pi.single q (1 : K) ∈ Submodule.span K {points a η i} := hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨c,?_⟩
  intro j
  have e := congrFun hc j
  simp at e
  simp [trace,Matrix.mul_apply,Matrix.single_apply,ite_and,e]

theorem varies (hr : Fintype.card I = 31) (regular : regularLines a η θ)
    (S : Set I) (hs : 27 ≤ S.ncard) :
    ∃ i ∈ S, points a θ i ∉ Submodule.span K {points a η i} := by
  classical
  by_contra! fixed
  have lines (i) (hi : i ∈ S) : lineTest a η i = ⊤ := regular i (fixed i hi)
  let g : (Fin 3 → M4 K) →ₗ[K] (↥S → K) :=
    LinearMap.pi fun i => ∑ j : Fin 3, points a η i.val j •
      ((LinearMap.proj i.val).comp (a.toCoefficients.beta.comp (LinearMap.proj j)))
  let h : (Fin 3 → M4 K) →ₗ[K] (↥Sᶜ → Fin 3 → K) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      (LinearMap.proj i.val).comp (a.toCoefficients.beta.comp (LinearMap.proj j))
  have form (B : Fin 3 → M4 K) (i : S) :
      g B i = ∑ j, points a η i.val j * trace (a.V i.val * B j) := by
    simp [g,LinearMap.sum_apply,Coefficients.beta,traceCoordinates]
  have inj : Function.Injective (g.prod h) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro B he
    have hb : g B = 0 := congrArg Prod.fst he
    have hd : h B = 0 := congrArg Prod.snd he
    have zero (q : Fin 4) :
        (∑ j : Fin 3, B j * (Matrix.single q j (1 : K) : Matrix (Fin 4) (Fin 3) K)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => a.exact_formula (Matrix.single q j (1 : K)) (B j)) ?_
      simp only [Coefficients.evaluate]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      by_cases hi : i ∈ S
      · obtain ⟨c,hc⟩ := flat_trace a η i (lines i hi) q
        have ee : (∑ j : Fin 3, trace (a.U i * Matrix.single q j (1 : K)) * trace (a.V i * B j)) =
            c * g B ⟨i,hi⟩ := by
          rw [form,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [hc,mul_assoc]
        rw [ee,hb,Pi.zero_apply,mul_zero,zero_smul]
      have hz (j : Fin 3) : trace (a.V i * B j) = 0 :=
        congrFun (congrFun hd ⟨i,hi⟩) j
      simp [hz]
    ext j r q
    have hqr := congrArg (fun C : Matrix (Fin 4) (Fin 3) K => C r j) (zero q)
    simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and] using hqr
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have card := Set.ncard_compl_add_ncard S
  rw [Nat.card_eq_fintype_card,hr] at card
  rw [Module.finrank_prod] at le
  simp only [M4,Module.finrank_pi_fintype,Module.finrank_matrix,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Set.fintypeCard_eq_ncard,finrank_self,smul_eq_mul] at le
  omega

end
end Rank39
