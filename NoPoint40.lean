module

public import FourCount40
public import DualLarge40

@[expose] public section

/-! A full dual kernel cannot contain the projections of the entire base
onto any one of its multiplier classes. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

open High39.Growth
namespace DualGrowth
open scoped Classical

theorem no_beta_part (hr : Fintype.card I = 39) (G : Set I) (i : I) (hi : i ∈ G)
    (zero : ∀ B, gammaOut a (coordinateProjection K G (a.toCoefficients.beta B)) = 0) : False := by
  let β := fun j => (LinearMap.proj j).comp a.toCoefficients.beta
  let α := fun j => (LinearMap.proj j).comp a.toCoefficients.alpha
  let α' := fun j => if j ∈ G then α j - α i else α j
  have eval (A B : M4 K) :
      A * B = ∑ j, (β j A * α' j B) • a.W j := by
    have h := zero A
    rw [gammaOut,Fintype.linearCombination_apply] at h
    have e : ∑ j, (α i B * coordinateProjection K G (a.toCoefficients.beta A) j) • a.W j = 0 := by
      simp_rw [mul_smul]
      rw [← Finset.smul_sum,h,smul_zero]
    rw [a.exact_formula,Coefficients.evaluate,← sub_zero (∑ j, (trace (a.U j * B) * trace (a.V j * A)) • a.W j),
      ← e,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_smul]
    change (α j B * β j A - α i B * coordinateProjection K G (a.toCoefficients.beta A) j) •
      a.W j = (β j A * α' j B) • a.W j
    congr 1
    by_cases hj : j ∈ G
    · rw [coordinateProjection_apply,Set.indicator_of_mem hj,show α' j = α j - α i from ite_eq_left hj,
        LinearMap.sub_apply]
      change α j B * β j A - α i B * β j A = _
      ring
    rw [coordinateProjection_apply,Set.indicator_of_notMem hj,show α' j = α j from ite_eq_right hj,
      mul_zero,sub_zero,mul_comm]
  let T := {j : I // j ≠ i}
  have reduced (A B : M4 K) :
      A * B = ∑ j : T, (β j.val A * α' j.val B) • a.W j.val := by
    rw [eval]
    apply Finset.sum_congr_set {j | j ≠ i} _ _ (fun _ _ => rfl)
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    simp [α',hi]
  have low := Rank39.square_length_ge_39 (fun j : T => β j.val) (fun j => α' j.val) (fun j => a.W j.val) reduced
  have hi : Fintype.card T < Fintype.card I :=
    Fintype.card_subtype_lt (p:=fun j : I => j ≠ i) (x:=i) (by simp)
  omega



theorem no_point_block [Infinite K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (tr : Triples a η)
    {L : Submodule K (I → K)} (base : B0 a η ≤ L) (q : L ≤ quiet a η)
    (i : I) (same : High39.Last.Class a η (coordinateComponent L i)) : False := by
  let G := coordinateComponent L i
  have hi : i ∈ G := mem_coordinateComponent_self L i
  obtain ⟨z,hz,zn⟩ := all_active p i
  have nz : coordinateSection K L G ≠ ⊥ := by
    rw [← coordinateProjection_map_eq_section L G (coordinateComponent_stable L i)]
    exact (Submodule.ne_bot_iff _).mpr ⟨_,⟨_,base hz,rfl⟩,fun h => zn
      ((show coordinateProjection K G z i = z i by simp [hi]).symm.trans (congrFun h i))⟩
  obtain ⟨pn,col⟩ := ordinary p hr same q nz i hi
  have size := line_two a rect p.hn hr.le _ _ (finrank_span_singleton pn) col
  apply no_beta_part (a:=a) hr G i hi
  intro B
  obtain ⟨x,hx,ex⟩ := project_beta tr base G (Or.inr (size.trans (by decide))) B
  obtain ⟨v,hv⟩ := unit_row p
  have h : gammaOut a (words a η v * coordinateProjection K G x) = 0 :=
    quiet_iff.mp (q (coordinateComponent_stable L i x hx)) v
  rwa [hv,one_mul,ex] at h

end DualGrowth
end
end Length39
#print axioms Length39.DualGrowth.no_point_block
