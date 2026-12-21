module

public import Secants
public import Columns39

@[expose] public section

/-! Matching parameters on two conics give a moving projective
frame on at least 27 labels. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

def relates (u v : I → Three K) (S : Set I) : Prop :=
  ∃ A : Square3 K, A.det ≠ 0 ∧ ∀ i ∈ S, ∃ r : K, r ≠ 0 ∧ A *ᵥ u i = r • v i

def liftQuad (p q : K[X]) : Square3 K :=
  !![q.coeff 0 ^ 2, 2*q.coeff 0*q.coeff 1, q.coeff 1 ^ 2;
     p.coeff 0*q.coeff 0, p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0, p.coeff 1*q.coeff 1;
     p.coeff 0 ^ 2, 2*p.coeff 0*p.coeff 1, p.coeff 1 ^ 2]

omit [Fintype I] in
theorem liftQuad_apply (p q : K[X]) (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (x y : K) (he : p.eval x = y * q.eval x) :
    liftQuad p q *ᵥ quad x = (q.eval x)^2 • quad y := by
  have vp : p.eval x = p.coeff 1*x + p.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp]
    simp
  have vq : q.eval x = q.coeff 1*x + q.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hq]
    simp
  have eq : liftQuad p q *ᵥ quad x = ![(q.eval x)^2,p.eval x * q.eval x,(p.eval x)^2] := by
    rw [vp,vq]
    funext i
    fin_cases i <;> simp [liftQuad,quad,mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  rw [eq,he]
  funext i
  fin_cases i <;> simp [quad] <;> ring

theorem three_labels (S : Set I) (h : 3 ≤ S.ncard) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  obtain ⟨j,hj,ji⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) i
  have le : ({i,j} : Set I).ncard ≤ 2 := by
    have e := Set.ncard_insert_le i {j}
    simpa using e
  obtain ⟨k,hk,ko⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (by omega : ({i,j} : Set I).ncard < S.ncard)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at ko
  exact ⟨i,hi,j,hj,k,hk,ji.symm,Ne.symm ko.1,Ne.symm ko.2⟩

theorem motion_from_triples (u v : I → Three K) (S : Set I)
    (hs : 3 ≤ S.ncard) (hv : triples v) (A : Square3 K)
    (ha : ∀ i ∈ S, ∃ r : K, r ≠ 0 ∧ A *ᵥ u i = r • v i) :
    relates u v S := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := three_labels S hs
  obtain ⟨a,an,ea⟩ := ha i hi
  obtain ⟨b,bn,eb⟩ := ha j hj
  obtain ⟨c,cn,ec⟩ := ha k hk
  have he := congrArg Matrix.det (cols_map A (u i) (u j) (u k))
  rw [ea,eb,ec,cols_weight,det_mul] at he
  have hn := mul_ne_zero (hv _ _ _ hij hik hjk) (mul_ne_zero (mul_ne_zero an bn) cn)
  rw [he] at hn
  exact ⟨A,(mul_ne_zero_iff.mp hn).1,ha⟩

theorem compare_conics (t s w : I → K) (H : Submodule K K[X])
    (c : Common t s w H) (g : Samples s t) (u v : I → Three K)
    (hu : onConic u s) (hv : onConic v t) :
    ∃ S : Set I, 27 ≤ S.ncard ∧ relates u v S := by
  obtain ⟨p,q,a⟩ := match_exists t s w H c g
  have bad4 := four_bad _ _ _ _ _ _ c a
  let S := (bad t s p q)ᶜ
  have hs : 27 ≤ S.ncard := by
    have cnt := Set.ncard_compl_add_ncard (bad t s p q)
    rw [Nat.card_eq_fintype_card,c.card] at cnt
    unfold S
    omega
  have vt := triples_of_conic _ _ c.ht hv
  obtain ⟨A,an,ha⟩ := hu
  obtain ⟨B,_,hb⟩ := hv
  refine ⟨S,hs,motion_from_triples _ _ _ (by omega) vt (B * (liftQuad p q * A⁻¹)) ?_⟩
  intro i hi
  obtain ⟨x,hx,ex⟩ := ha i
  obtain ⟨y,hy,ey⟩ := hb i
  have hn := fit_denom t s p q a.cop i hi
  have rel := liftQuad_apply _ _ a.dp a.dq _ _ (fit_value t s p q i hi)
  refine ⟨x * q.eval (s i)^2 * y⁻¹,
    mul_ne_zero (mul_ne_zero hx (pow_ne_zero _ hn)) (inv_ne_zero hy),?_⟩
  rw [ex,ey,mulVec_smul,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec _ A⁻¹ A,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr an),one_mulVec,rel,mulVec_smul,
    smul_smul,smul_smul,inv_mul_cancel_right₀ hy]

end
end Rank39
