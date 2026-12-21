module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! A rank-one commutator vanishes on the joint orbit of its image.
A simultaneous eigenfunctional then cuts that orbit down to the requested dimension. -/
namespace Length39.LowComm
open Module
noncomputable section

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
  {A B : End K X} {k : X} {l : Dual K X}

private theorem moved (fac : A * B - B * A = l.smulRight k)
    (d : ℕ) (prev : ∀ i < d, ∀ j : ℕ, l ((A ^ i) ((B ^ j) k)) = 0)
    (i : ℕ) (hi : i ≤ d) (j : ℕ) :
    B ((A ^ i) ((B ^ j) k)) = (A ^ i) ((B ^ (j+1)) k) := by
  induction i with
  | zero => simp [pow_succ' B]
  | succ i ih =>
    have h := DFunLike.congr_fun fac ((A ^ i) ((B ^ j) k))
    change A (B _) - B (A _) = l ((A ^ i) ((B ^ j) k)) • k at h
    rw [prev i hi j, zero_smul, sub_eq_zero, ih (by omega)] at h
    rw [pow_succ' A, End.mul_apply, End.mul_apply]
    exact h.symm

private theorem moved_pow (fac : A * B - B * A = l.smulRight k)
    (d : ℕ) (prev : ∀ i < d, ∀ j : ℕ, l ((A ^ i) ((B ^ j) k)) = 0)
    (i : ℕ) (hi : i ≤ d) (j : ℕ) :
    (B ^ j) ((A ^ i) k) = (A ^ i) ((B ^ j) k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' B, End.mul_apply, ih, ← pow_succ' B]
    exact moved fac d prev i hi j

variable [FiniteDimensional K X]

/-- Expand the commutator of a power, moving one factor at a time cyclically
through the trace. The induction hypothesis makes every contribution equal. -/
private theorem tr_word (fac : A * B - B * A = l.smulRight k)
    (d : ℕ) (prev : ∀ i < d, ∀ j : ℕ, l ((A ^ i) ((B ^ j) k)) = 0)
    (j n i : ℕ) (hi : i + n = d + 1) :
    LinearMap.trace K X ((A ^ n * B - B * A ^ n) * B ^ j * A ^ i) =
      n • l ((A ^ d) ((B ^ j) k)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have split : A ^ (n+1) * B - B * A ^ (n+1) =
        A * (A ^ n * B - B * A ^ n) + (A * B - B * A) * A ^ n := by
      rw [pow_succ' A, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        sub_add_sub_cancel]
    have e : (A * B - B * A) * A ^ n * B ^ j * A ^ i =
        (l.comp (A ^ n * B ^ j * A ^ i)).smulRight k := by
      rw [fac]
      rfl
    rw [split, add_mul, add_mul, map_add, e, LinearMap.trace_smulRight,
      LinearMap.comp_apply, End.mul_apply, End.mul_apply, moved_pow fac d prev i (by omega) j,
      ← End.mul_apply, ← pow_add, show n+i=d by omega]
    rw [mul_assoc A, mul_assoc A, LinearMap.trace_mul_comm K A, mul_assoc _ (A ^ i),
      ← pow_succ, ih (i+1) (by omega), succ_nsmul]

/-- The trace on the left vanishes by cyclicity when the last factor is the identity. -/
private theorem vanishes [CharZero K] (fac : A * B - B * A = l.smulRight k)
    (d : ℕ) (j : ℕ) : l ((A ^ d) ((B ^ j) k)) = 0 := by
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    have tr := tr_word fac d ih j (d+1) 0 (by omega)
    rw [pow_zero, mul_one, sub_mul, map_sub, mul_assoc B, LinearMap.trace_mul_comm K B,
      mul_assoc, mul_assoc, ← pow_succ' B, ← pow_succ B, sub_self, nsmul_eq_mul] at tr
    exact (mul_eq_zero.mp tr.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- A common eigenvector for the dual pair defines a stable hyperplane. -/
private theorem hyperplane [IsAlgClosed K] [Nontrivial X]
    (comm : ∀ x, A (B x) = B (A x)) :
    ∃ H : Submodule K X, finrank K H + 1 = finrank K X ∧
      (∀ x ∈ H, A x ∈ H) ∧ (∀ x ∈ H, B x ∈ H) := by
  obtain ⟨a, ha⟩ := End.exists_eigenvalue A.dualMap
  let U := End.eigenspace A.dualMap a
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr ha
  have stable : ∀ f ∈ U, B.dualMap f ∈ U := by
    intro f hf
    unfold U at hf ⊢
    rw [End.mem_eigenspace_iff] at hf ⊢
    have e : A.dualMap (B.dualMap f) = B.dualMap (A.dualMap f) := by
      ext x
      simp only [LinearMap.dualMap_apply, comm]
    rw [e, hf, map_smul]
  obtain ⟨b,hb⟩ := End.exists_eigenvalue (K:=K) (V:=U) (B.dualMap.restrict stable)
  obtain ⟨f,hf⟩ := hb.exists_hasEigenvector
  have ea := End.mem_eigenspace_iff.mp f.property
  have eb : B.dualMap f.val = b • f.val := congrArg Subtype.val hf.apply_eq_smul
  have nz : f.val ≠ 0 := fun e => hf.2 (Subtype.ext e)
  have lower : 1 ≤ finrank K f.val.range :=
    Submodule.one_le_finrank_iff.mpr (fun h => nz (LinearMap.range_eq_bot.mp h))
  have upper := f.val.range.finrank_le
  rw [finrank_self] at upper
  refine ⟨f.val.ker, ?_, ?_, ?_⟩
  · have sum := f.val.finrank_range_add_finrank_ker
    omega
  · intro x hx
    change f.val x = 0 at hx
    change (A.dualMap f.val) x = 0
    rw [ea, LinearMap.smul_apply, hx, smul_zero]
  · intro x hx
    change f.val x = 0 at hx
    change (B.dualMap f.val) x = 0
    rw [eb, LinearMap.smul_apply, hx, smul_zero]

private theorem take_three [IsAlgClosed K] (n : ℕ) (U : Submodule K X)
    (dim : finrank K U = n + 3)
    (ha : ∀ x ∈ U, A x ∈ U) (hb : ∀ x ∈ U, B x ∈ U)
    (comm : ∀ x ∈ U, A (B x) = B (A x)) :
    ∃ W : Submodule K X, finrank K W = 3 ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) := by
  induction n generalizing U with
  | zero => exact ⟨U, dim, ha, hb, comm⟩
  | succ n ih =>
    have : Nontrivial U := finrank_pos_iff.mp (show 0 < finrank K U by omega)
    obtain ⟨H,hH,hA,hB⟩ := hyperplane (A:=A.restrict ha) (B:=B.restrict hb)
      (fun x => Subtype.ext (comm x x.property))
    apply ih (H.map U.subtype)
    · rw [Submodule.finrank_map_subtype_eq]
      omega
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_, hA x hx, rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_, hB x hx, rfl⟩
    · exact fun x hx => comm x (Submodule.map_subtype_le U H hx)

/-- Cut a commuting invariant space down to dimension three. -/
theorem three [IsAlgClosed K] (U : Submodule K X) (dim : 3 ≤ finrank K U)
    (ha : ∀ x ∈ U, A x ∈ U) (hb : ∀ x ∈ U, B x ∈ U)
    (comm : ∀ x ∈ U, A (B x) = B (A x)) :
    ∃ W : Submodule K X, finrank K W = 3 ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) :=
  take_three (finrank K U - 3) U (by omega) ha hb comm

/-- The joint orbit of the image of a rank-one commutator is a commuting subspace. -/
theorem orbit [CharZero K] (_d : finrank K X = 5) (A B : End K X)
    (k : X) (nz : k ≠ 0) (comm : ∀ x, A (B x) - B (A x) ∈ Submodule.span K {k}) :
    ∃ W : Submodule K X, k ∈ W ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K nz
  let l : Dual K X := f.comp (A * B - B * A)
  have fac : A * B - B * A = l.smulRight k := by
    ext x
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (comm x)
    change A (B x) - B (A x) = f (A (B x) - B (A x)) • k
    rw [← hc, map_smul, hf, smul_eq_mul, mul_one]
  let S : Set X := {x | ∃ i j : ℕ, (A ^ i) ((B ^ j) k) = x}
  let U := Submodule.span K S
  have mem (i j : ℕ) : (A ^ i) ((B ^ j) k) ∈ U := Submodule.subset_span ⟨i,j,rfl⟩
  have ha : ∀ x ∈ U, A x ∈ U := by
    change U ≤ U.comap A
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact (show A ((A ^ i) ((B ^ j) k)) ∈ U by
      simpa only [pow_succ' A, End.mul_apply] using mem (i+1) j)
  have hb : ∀ x ∈ U, B x ∈ U := by
    change U ≤ U.comap B
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    change B ((A ^ i) ((B ^ j) k)) ∈ U
    rw [moved fac i (fun m _ => vanishes fac m) i le_rfl j]
    exact mem i (j+1)
  have hk : k ∈ U := by simpa using mem 0 0
  have killed : U ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    exact vanishes fac i j
  refine ⟨U, hk, ha, hb, ?_⟩
  intro x hx
  apply sub_eq_zero.mp
  change (A * B - B * A) x = 0
  rw [fac, LinearMap.smulRight_apply, show l x = 0 from killed hx, zero_smul]

/-- The dimension-five case. The trace and invariant-flag steps above apply in all dimensions. -/
theorem flag [IsAlgClosed K] [CharZero K] (d : finrank K X = 5) (A B : End K X)
    (k : X) (nz : k ≠ 0) (orbit : 3 ≤ finrank K (Submodule.span K {k, A k, B k}))
    (comm : ∀ x, A (B x) - B (A x) ∈ Submodule.span K {k}) :
    ∃ W : Submodule K X, finrank K W = 3 ∧
      (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) ∧
      (∀ x ∈ W, A (B x) = B (A x)) := by
  obtain ⟨U, hk, ha, hb, hc⟩ := Length39.LowComm.orbit d A B k nz comm
  have lo : 3 ≤ finrank K U := by
    refine orbit.trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hk
    · exact ha _ hk
    · exact hb _ hk
  exact three U lo ha hb hc

end
end Length39.LowComm

#print axioms Length39.LowComm.orbit
#print axioms Length39.LowComm.three
#print axioms Length39.LowComm.flag
