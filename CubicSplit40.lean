module

public import CubicUnit40

@[expose] public section

/-! A single cubic divisor suffices. No distinction according
to root multiplicity is needed. -/
namespace Length39.Small.Pin
open Matrix Module MMRank Projection44 Polynomial Forms Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}

variable {g q : K[X]}


structure Split (a : Square K I) (η : V K) (S : Set (V K)) (g q : K[X]) extends Model5 a η S g q where
  T : V K ≃ₗ[K] V K
  ℓ : Dual K K[X]
  kill : ∀ w, g ∣ w → ℓ w = 0
  read : ∀ u v h, T u ⬝ᵥ (v ᵥ* (model.C h).val) =
    ℓ ((model.P u).val * ((model.P v).val * h.val))
  p : K[X]
  r : K[X]
  dp : p.natDegree = 3
  dr : r.natDegree = 2
  norm : p.Monic
  prod : p*r = g

theorem Model5.exists_split [IsAlgClosed K] (A : Model5 a η S g q) : Nonempty (Split a η S g q) := by
  obtain ⟨p,hp,pn,r,hr,h⟩ := Forms.split (n:=3) (m:=2) (hom.mpr A.deg.le) A.mon.ne_zero
  change p*r = g at h
  have rn : r ≠ 0 := fun e => A.mon.ne_zero (h.symm.trans (by rw [e,mul_zero]))
  have e := natDegree_mul pn rn
  rw [h,A.deg] at e
  have p3 := hom.mp hp
  have r2 := hom.mp hr
  have lead := leadingCoeff_ne_zero.mpr pn
  obtain ⟨T,L,kill,read⟩ := A.pair
  refine ⟨A,T,L,kill,read,p*C p.leadingCoeff⁻¹,C p.leadingCoeff*r,?_,?_,
    monic_mul_leadingCoeff_inv pn,?_⟩
  · rw [natDegree_mul_C (inv_ne_zero lead)]
    omega
  · rw [natDegree_C_mul lead]
    omega
  rw [mul_assoc,← mul_assoc (C p.leadingCoeff⁻¹),← map_mul,inv_mul_cancel₀ lead,map_one,one_mul,h]

namespace Split
variable (A : Split a η S g q)
include A

theorem c_inj : Function.Injective A.cubics := fun _ _ h => A.model.P.injective (Subtype.ext h)

abbrev u (i : ℕ) := A.model.P.symm (mon K 4 i)
abbrev w := A.model.P.symm ⟨A.p,hom.mpr A.dp.le⟩
abbrev b := A.model.P.symm ⟨A.r,hom.mpr (A.dr.le.trans (by decide))⟩
abbrev t := A.model.P.symm ⟨X*A.r,xm (hom.mpr A.dr.le)⟩
abbrev next := A.u 3 - A.w

theorem uval {i : ℕ} (hi : i < 4) : A.cubics (A.u i) = X^i :=
  (congrArg Subtype.val (A.model.P.apply_symm_apply _)).trans (mon_val hi)

theorem wval : A.cubics A.w = A.p := congrArg Subtype.val (A.model.P.apply_symm_apply _)
theorem bval : A.cubics A.b = A.r := congrArg Subtype.val (A.model.P.apply_symm_apply _)
theorem tval : A.cubics A.t = X*A.r := congrArg Subtype.val (A.model.P.apply_symm_apply _)

theorem wn : A.w ≠ 0 := fun e => A.norm.ne_zero (A.wval.symm.trans (by rw [e,map_zero]))

theorem rn : A.r ≠ 0 := fun e => by
  have d := A.dr
  rw [e,natDegree_zero] at d
  contradiction

theorem bn : A.b ≠ 0 := fun e => A.rn (A.bval.symm.trans (by rw [e,map_zero]))

theorem out : A.T A.t ∉ Submodule.span K {A.T A.b} := by
  intro mem
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp mem
  rw [← map_smul] at h
  have e := congrArg A.cubics (A.T.injective h)
  rw [map_smul,A.bval,A.tval] at e
  exact x_not_eigen A.rn c e.symm

theorem from_four (W : Submodule K (V K)) (u0 : A.u 0 ∈ W) (u1 : A.u 1 ∈ W)
    (u2 : A.u 2 ∈ W) (w : A.w ∈ W) : ∀ z : V K, z ∈ W := by
  have expand (z : V K) : z = ∑ i : Fin 4, (A.cubics z).coeff i.val • A.u i.val := by
    have e := congrArg A.model.P.symm (mon_sum (A.model.P z))
    rw [LinearEquiv.symm_apply_apply,map_sum] at e
    simp only [map_smul] at e
    exact e
  have e := expand A.w
  rw [Fin.sum_univ_four,A.wval,show (3 : Fin 4).val = 3 from rfl,show A.p.coeff 3 = 1 from A.dp ▸ A.norm.coeff_natDegree,
    one_smul] at e
  have u3 : A.u 3 ∈ W := by
    exact (Submodule.add_mem_iff_right W (W.add_mem (W.add_mem (W.smul_mem _ u0) (W.smul_mem _ u1))
      (W.smul_mem _ u2))).mp (e ▸ w)
  intro z
  rw [expand z]
  apply Submodule.sum_mem
  intro i _
  apply W.smul_mem
  fin_cases i
  · exact u0
  · exact u1
  · exact u2
  exact u3


end Split

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Split.from_four
