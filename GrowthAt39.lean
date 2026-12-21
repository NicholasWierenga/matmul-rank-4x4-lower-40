module

public import Rank39

@[expose] public section

/-! If the full second conductor has dimension at most four,
the full product grows by at least four. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Growth

theorem no_redundancy (hr : Fintype.card I = 39) (y : I → K) (zero : gammaOut a y = 0)
    (i : I) (yi : y i ≠ 0) (same : ∀ j, y j ≠ 0 → a.U j = a.U i) : False := by
  classical
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let β' := fun j => β j - (y j / y i) • β i
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  have eval (A B : M4 K) :
      A * B = ∑ j, (β' j A * α j B) • a.W j := by
    let c := α i B * β i A / y i
    have h : (∑ j, (c*y j) • a.W j) = 0 := by
      simp only [mul_smul,← Finset.smul_sum]
      rw [gammaOut,Fintype.linearCombination_apply] at zero
      rw [zero,smul_zero]
    rw [a.exact_formula,Coefficients.evaluate,← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),
      ← h,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_smul]
    change (α j B * β j A - c * y j) • a.W j = _
    have defn : β' j A = β j A - y j / y i * β i A := rfl
    rw [defn]
    congr 1
    by_cases e : y j = 0
    · rw [e,mul_zero,zero_div,zero_mul,sub_zero,sub_zero,mul_comm]
    have eq : α j B = α i B := by
      change trace (a.U j * B) = trace (a.U i * B)
      rw [same j e]
    rw [eq]
    unfold c
    ring
  let T := {j : I // j ≠ i}
  have reduced (A B : M4 K) :
      A * B = ∑ j : T, (β' j.val A * α j.val B) • a.W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [β',div_self yi]
  have low := Rank39.square_length_ge_39 (fun j : T => β' j.val) (fun j => α j.val) (fun j => a.W j.val) reduced
  have hi : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega



theorem not_stable (prep : Prepared a η) (hr : Fintype.card I = 39)
    (stable : Rank344.M a η * allProducts a η ≤ allProducts a η) : False := by
  have ex : ∃ i, 2 ≤ (a.U i).rank := by
    by_contra! no
    have cap := rank_one_cost a.rotate.rotate (fun i => Nat.le_of_lt_succ (no i))
    omega
  obtain ⟨i,hi⟩ := ex
  let C := (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have eq := le_antisymm stable (le_mul_of_one_mem _ _ prep.h1)
  have vanish : allProducts a η ≤ C := by
    apply invariant_le_of_pointWords _ _ C prep.h1 eq
    intro y hy py
    by_contra yn
    apply no_redundancy (a:=a) hr y (silent_product prep hy) i yn
    intro j hj
    exact wide_constant prep i hi j (fun m hm =>
      (isPointWord_iff_constant_on_support _ y).mp py |>.2 m hm i j yn hj)
  obtain ⟨z,hz,zn⟩ := all_active prep i
  exact zn (vanish (le_mul_of_one_mem (Rank344.M a η) (B0 a η) prep.h1 hz))


theorem if_four {a : Square K I} {η : V K} (prep : Prepared a η) (hr : Fintype.card I = 39)
    (low : finrank K (fullZ a η) ≤ 4) : 16 ≤ finrank K (allProducts a η) := by
  have bound := full_product_lower prep
  by_contra! small
  have hm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ prep.hη),Fintype.card_fin]
  have eq : finrank K (allProducts a η) = 15 := by omega
  exact not_stable prep hr (stable_four (B0 a η) hm prep.h1 (all_active prep) prep.hnz
    (b_dim _ _ prep.hη) eq low)


end
end Length39
