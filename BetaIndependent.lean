module

public import ThreeLabels

@[expose] public section

/-! On any set of equal first coefficients the second readings are
independent, by minimality of a length-38 algorithm. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

theorem beta_relation (a : Square K I) (hr : Fintype.card I = 38)
    (y : I → K) (zero : ∀ A, ∑ j, y j * a.toCoefficients.beta A j = 0)
    (i : I) (yi : y i ≠ 0) (same : ∀ j, y j ≠ 0 → a.U j = a.U i) : False := by
  classical
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  let W := fun j => a.W j - (y j / y i) • a.W i
  have eval (A B : M4 K) :
      A * B = ∑ j, (β j A * α j B) • W j := by
    let c := α i B / y i
    have h : (∑ j, (c * (y j * β j A)) • a.W i) = 0 := by
      rw [← Finset.sum_smul,← Finset.mul_sum]
      change (c * ∑ j, y j * a.toCoefficients.beta A j) • a.W i = 0
      rw [zero,mul_zero,zero_smul]
    rw [a.exact_formula,Coefficients.evaluate,← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),
      ← h,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (α j B * β j A) • a.W j - (c * (y j * β j A)) • a.W i =
      (β j A * α j B) • (a.W j - (y j / y i) • a.W i)
    rw [smul_sub]
    congr 1
    · rw [mul_comm]
    rw [← mul_smul]
    congr 1
    by_cases e : y j = 0
    · rw [e,zero_mul,mul_zero,zero_div,mul_zero]
    have eq : α j B = α i B := by
      change trace (a.U j * B) = trace (a.U i * B)
      rw [same j e]
    rw [eq]
    unfold c
    ring
  let T := {j : I // j ≠ i}
  have reduced (A B : M4 K) :
      A * B = ∑ j : T, (β j.val A * α j.val B) • W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [W,div_self yi]
  have low := square_length_ge_38 (fun j : T => β j.val) (fun j => α j.val)
    (fun j => W j.val) reduced
  have hi : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega

theorem beta_match (a : Square K I) (hr : Fintype.card I = 38)
    (G : Set I) (same : ∀ i ∈ G, ∀ j ∈ G, a.U j = a.U i)
    (b : I → K) : ∃ B : M4 K, ∀ i ∈ G, a.toCoefficients.beta B i = b i := by
  classical
  let P : Submodule K (I → K) := Submodule.pi G (fun _ => ⊥)
  have mem : b ∈ a.toCoefficients.beta.range ⊔ P := by
    by_contra bad
    obtain ⟨L,nb,van⟩ := Submodule.exists_le_ker_of_notMem bad
    let y := fun i => L (Pi.single i 1)
    have formula (z : I → K) : ∑ i, y i * z i = L z := by
      have e : (∑ i, z i • (Pi.single i 1 : I → K)) = z := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      conv_rhs => rw [← e,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    have act (i : I) (h : y i ≠ 0) : i ∈ G := by
      by_contra no
      have zero : Pi.single i 1 ∈ P := by
        apply Submodule.mem_pi.mpr
        intro j hj
        have ne : j ≠ i := fun h => no (h ▸ hj)
        simp [Pi.single_eq_of_ne ne]
      exact h (van (Submodule.mem_sup_right zero))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show y ≠ 0 from by
      intro zero
      exact nb ((formula b).symm.trans (by simp [zero])))
    refine beta_relation a hr y (fun A => (formula _).trans ?_) i hi
      (fun j hj => same i (act i hi) j (act j hj))
    exact van (Submodule.mem_sup_left ⟨_,rfl⟩)
  obtain ⟨_,⟨B,rfl⟩,x,hx,rfl⟩ := Submodule.mem_sup.mp mem
  exact ⟨B,fun i hi => by rw [Pi.add_apply,show x i = 0 from (Submodule.mem_pi.mp hx _ hi),add_zero]⟩

end
end High39.Last
