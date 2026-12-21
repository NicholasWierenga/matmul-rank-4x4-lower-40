module

public import TraceWord344
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! A pair with a nonzero rank-one commutator has a common
left eigenvector vanishing on the commutator range. -/
namespace Rect33.Commuting
open Module
noncomputable section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {X Y : End K W} {b : W} {f : Dual K W}
variable (eq : X * Y - Y * X = f.smulRight b)

theorem common [IsAlgClosed K] [Nontrivial W] (P Q : End K W)
    (e : ∀ x, P (Q x) = Q (P x)) :
    ∃ x : W, x ≠ 0 ∧ ∃ c d : K, P x = c • x ∧ Q x = d • x := by
  obtain ⟨c,hc⟩ := P.exists_eigenvalue
  let L := P.eigenspace c
  have stable (x : L) : Q x.val ∈ L := by
    apply End.mem_eigenspace_iff.mpr
    rw [e,End.mem_eigenspace_iff.mp x.property,map_smul]
  let T : End K L := (Q.domRestrict L).codRestrict L stable
  let _ : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hc
  obtain ⟨d,hd⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := hd.exists_hasEigenvector
  exact ⟨x.val,fun he => hx.2 (Subtype.ext he),c,d,End.mem_eigenspace_iff.mp x.property,
    congrArg Subtype.val hx.apply_eq_smul⟩

omit [FiniteDimensional K W] in
def ann (X Y : End K W) (b : W) : Submodule K (Dual K W) where
  carrier := { l | ∀ i j : ℕ, l ((X ^ i) ((Y ^ j) b)) = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro l m lh mh i j
    rw [LinearMap.add_apply,lh i j,mh i j,add_zero]
  smul_mem' := by
    intro c l lh i j
    rw [LinearMap.smul_apply,lh i j,smul_zero]

omit [FiniteDimensional K W] in
theorem annihilates (l : ann X Y b) : l.val b = 0 := by
  simpa using l.property 0 0

variable [CharZero K] [IsAlgClosed K]
include eq

theorem left_eigen (fn : f ≠ 0) :
    ∃ l : Dual K W, l ≠ 0 ∧ l b = 0 ∧ ∃ c d : K,
      (∀ x, l (X x) = c * l x) ∧ (∀ x, l (Y x) = d * l x) := by
  let A := ann X Y b
  have stableX (l : A) : X.dualMap l.val ∈ A := by
    intro i j
    have h := l.property (i+1) j
    rw [pow_succ',End.mul_apply] at h
    exact h
  have stableY (l : A) : Y.dualMap l.val ∈ A := by
    intro i j
    change l.val (Y ((X ^ i) ((Y ^ j) b))) = 0
    rw [pushX eq _ (vanishing eq j)]
    have h := l.property i (j+1)
    rw [pow_succ',End.mul_apply] at h
    exact h
  let P : End K A := (X.dualMap.domRestrict A).codRestrict A stableX
  let Q : End K A := (Y.dualMap.domRestrict A).codRestrict A stableY
  let _ : Nontrivial A := Submodule.nontrivial_iff_ne_bot.mpr
    (A.ne_bot_iff.mpr ⟨f,fun i j => vanishing eq j i,fn⟩)
  have commute (l : A) : P (Q l) = Q (P l) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change l.val (Y (X x)) = l.val (X (Y x))
    have h := congrArg l.val (DFunLike.congr_fun eq x)
    rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,LinearMap.smulRight_apply,
      map_sub,map_smul,annihilates l,smul_zero,sub_eq_zero] at h
    exact h.symm
  obtain ⟨l,ln,c,d,hc,hd⟩ := common (K:=K) (W:=A) P Q commute
  exact ⟨l.val,fun e => ln (Subtype.ext e),annihilates l,c,d,
    fun x => DFunLike.congr_fun (congrArg Subtype.val hc) x,
    fun x => DFunLike.congr_fun (congrArg Subtype.val hd) x⟩

end
end Rect33.Commuting
#print axioms Rect33.Commuting.left_eigen
