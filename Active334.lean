module

public import Coeffs334
public import Pairs334

@[expose] public section

/-! All four projections of every residual second coefficient are
nonzero on the conductor. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t) (η : P K)

def factor (j : Fin 4) : K :=
  if j = 3 then 1 else firstAt a (t j) (e.v ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩)

theorem factor_ne (j : Fin 4) : factor a t e j ≠ 0 := by
  fin_cases j
  · exact e.regular 0
  · exact e.regular 1
  · exact e.regular 2
  exact one_ne_zero

def axis (i : I) : Fin 4 → K :=
  ![word a η (e.v 0) i,word a η (e.v 1) i,word a η (e.v 2) i,0]

def side (j : Fin 4) := (if j = 3 then (-1 : K) else 1) * factor a t e j

theorem side_ne (j : Fin 4) : side a t e j ≠ 0 := by
  exact mul_ne_zero (by split <;> simp) (factor_ne a t e j)

theorem system_all (w : Window a η) (i : I) (j : Fin 4) :
    side a t e j • pos a t f η i j + adj a t f e η i 3 =
      axis a t e η i j • place a η i := by
  fin_cases j
  · unfold side
    rw [ite_eq_right (by decide),one_mul]
    exact system_eq a t f e η w i 0
  · unfold side
    rw [ite_eq_right (by decide),one_mul]
    exact system_eq a t f e η w i 1
  · unfold side
    rw [ite_eq_right (by decide),one_mul]
    exact system_eq a t f e η w i 2
  change ((-1 : K) * factor a t e 3) • _ + factor a t e 3 • _ = (0 : K) • _
  erw [mul_smul,neg_one_smul,neg_add_cancel,zero_smul]

variable [IsAlgClosed K] (w : Window a η) (hz : finrank K (Z a η) = 4)
  (ht : Function.Injective (fun j => (t j).support))
include w hz ht

theorem pos_test (i : I) (j k : Fin 4) (jk : j ≠ k) (h : part a t f η i j ≠ 0) :
    ∃ z : Z a η, pos a t f η i j z ≠ 0 ∧ pos a t f η i k z = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, part a t f η i j x ≠ 0 := by
    by_contra! hh
    exact h (LinearMap.ext hh)
  obtain ⟨z,he⟩ := (pair_coords a t η w hz ht j k jk).2 (x,0)
  have hj : atomWord a η (t j) z = x := congrArg Prod.fst he
  have hk : atomWord a η (t k) z = 0 := congrArg Prod.snd he
  refine ⟨z,?_,?_⟩
  · rwa [pos,LinearMap.comp_apply,hj]
  rw [pos,LinearMap.comp_apply,hk,map_zero]

theorem other_part (i : I) (hi : Residual a t i) (j : Fin 4) :
    ∃ k, k ≠ j ∧ part a t f η i k ≠ 0 := by
  by_contra! none
  obtain ⟨l,hl⟩ := part_active a t f η w i
  have lj : l = j := Classical.byContradiction fun h => hl (none l h)
  subst l
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨z,hn,_⟩ := pos_test a t f η w hz ht i j k hk.symm hl
  have eq (u : P K) : firstAt a (t j) u * pos a t f η i j z = word a η u i * z.val i := by
    have h := position_eq a t f η w i u
    rw [Finset.sum_eq_single j] at h
    · exact DFunLike.congr_fun h z
    · intro l _ lj
      rw [pos,none l lj,LinearMap.zero_comp,smul_zero]
    simp
  obtain ⟨v,hv⟩ := first_onto a (t j)
  have zn : z.val i ≠ 0 := by
    intro hz'
    have h := eq v
    rw [hv,one_mul,hz',mul_zero] at h
    exact hn h
  apply hi j
  apply (support_iff a η w (t j) i).mpr
  apply Submodule.mem_span_singleton.mpr
  refine ⟨pos a t f η i j z / z.val i,?_⟩
  funext r
  have h := eq (Pi.single r 1)
  change (Pi.single r (1 : K) ⬝ᵥ (t j).first) * _ =
      trace (a.U i * vecMulVec η (Pi.single r 1)) * z.val i at h
  rw [mul_vecMulVec,trace_vecMulVec] at h
  simp only [single_dotProduct, dotProduct_single,one_mul,mul_one] at h
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,mul_comm _ ((t j).first r),h,
    mul_div_cancel_right₀ _ zn]

omit w hz ht [IsAlgClosed K] in
theorem system_scalar (w : Window a η) (i : I) (j : Fin 4) (z : Z a η) :
    side a t e j * pos a t f η i j z + adj a t f e η i 3 z =
      axis a t e η i j * z.val i :=
  DFunLike.congr_fun (system_all a t f e η w i j) z

theorem every_part (i : I) (hi : Residual a t i) (j : Fin 4) :
    part a t f η i j ≠ 0 := by
  intro zero
  let E := Classical.choice (first_frame a t η w hz ht)
  obtain ⟨k,hk⟩ := part_active a t f η w i
  obtain ⟨l,lk,hl⟩ := other_part a t f η w hz ht i hi k
  have he (r) (z) := system_scalar a t f E η w i r z
  have zero_eq (z) : adj a t f E η i 3 z = axis a t E η i j * z.val i := by
    have h := he j z
    rwa [pos,zero,LinearMap.zero_comp,LinearMap.zero_apply,mul_zero,zero_add] at h
  obtain ⟨z,zn,zk⟩ := pos_test a t f η w hz ht i l k lk hl
  have zi : z.val i ≠ 0 := by
    intro h
    have b := he l z
    rw [zero_eq,h,mul_zero,mul_zero,add_zero] at b
    exact mul_ne_zero (side_ne a t E l) zn b
  have eq : axis a t E η i j = axis a t E η i k := by
    apply mul_right_cancel₀ zi
    have h := he k z
    rwa [zk,mul_zero,zero_add,zero_eq] at h
  obtain ⟨z',zn',_⟩ := pos_test a t f η w hz ht i k l lk.symm hk
  have b := he k z'
  rw [zero_eq,eq,add_eq_right] at b
  exact mul_ne_zero (side_ne a t E k) zn' b

include f in
theorem axis_inj (i : I) (hi : Residual a t i) :
    Function.Injective (axis a t e η i) := by
  intro j k eq
  by_contra jk
  obtain ⟨z,zn,zk⟩ := pos_test a t f η w hz ht i j k jk (every_part a t f η w hz ht i hi j)
  have h := system_scalar a t f e η w i j z
  have g := system_scalar a t f e η w i k z
  rw [zk,mul_zero,zero_add] at g
  rw [g,eq,add_eq_right] at h
  exact mul_ne_zero (side_ne a t e j) zn h

end
end Rank334

#print axioms Rank334.other_part
