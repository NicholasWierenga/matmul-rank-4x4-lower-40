module

public import Shorten344

@[expose] public section

/-! A partial shift with a codimension-one domain produces a cyclic
sequence, provided it has no eigenvector in its domain. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

def orbit (T : Module.End K X) (x : X) (n : ℕ) :=
  Submodule.span K ((fun j : ℕ => (T ^ j) x) '' Set.Iio n)

omit [FiniteDimensional K X] in
theorem in_orbit (T : Module.End K X) (x : X) {j n : ℕ} (h : j < n) :
    (T ^ j) x ∈ orbit T x n := Submodule.subset_span ⟨j,h,rfl⟩

theorem orbit_full [IsAlgClosed K] (T : Module.End K X) (x : X) (xn : x ≠ 0)
    (dim : finrank K X = 6)
    (G : Submodule K X) (live : ∀ j : ℕ, j < 5 → (T ^ j) x ∈ G)
    (none : ∀ v ∈ G, v ≠ 0 → ∀ c : K, T v ≠ c • v) :
    orbit T x 6 = ⊤ := by
  have step (n : ℕ) (hn : n < 6) : orbit T x n < orbit T x (n+1) := by
    have le : orbit T x n ≤ orbit T x (n+1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact in_orbit _ _ (Nat.lt_succ_of_lt hj)
    apply lt_of_le_of_ne le
    intro eq
    have mem : x ∈ orbit T x n := by
      rw [eq]
      simpa using in_orbit T x (Nat.zero_lt_succ n)
    let S := orbit T x n
    have sub : S ≤ G := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact live j (lt_of_lt_of_le (show j < n from hj) (by omega))
    have into : S ≤ S.comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change T ((T ^ j) x) ∈ S
      have h := in_orbit T x (Nat.succ_lt_succ (show j < n from hj))
      rw [← eq,pow_succ',Module.End.mul_apply] at h
      exact h
    let F : Module.End K S := (T.domRestrict S).codRestrict S (fun v => into v.property)
    let _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
      (S.ne_bot_iff.mpr ⟨x,mem,xn⟩)
    obtain ⟨c,hc⟩ := F.exists_eigenvalue
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    exact none _ (sub v.property) (fun h => hv.2 (Subtype.ext h)) c
      (congrArg Subtype.val hv.apply_eq_smul)
  have low (n : ℕ) (hn : n ≤ 6) : n ≤ finrank K (orbit T x n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have h := Submodule.finrank_lt_finrank_of_lt (step n hn)
      exact Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hn)) h
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (dim.le.trans (low 6 le_rfl))

theorem chain [IsAlgClosed K] (L R : X →ₗ[K] Y)
    (size : finrank K X = 6) (dy : finrank K Y = 7)
    (li : Function.Injective L) (nz : ∀ v : X, v ≠ 0 → ∀ c : K, R v ≠ c • L v) :
    ∃ r : ℕ → X, Submodule.span K (r '' Set.Iio 6) = ⊤ ∧
      ∀ j, j < 5 → L (r (j+1)) = R (r j) := by
  let T : Module.End K X := L.leftInverse.comp R
  let q := L.range.mkQ.comp R
  let w : X →ₗ[K] Fin 5 → (Y ⧸ L.range) := LinearMap.pi (fun j => q.comp (T ^ j.val))
  have d : finrank K (Y ⧸ L.range) = 1 := by
    rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj li,dy,size]
  have small : finrank K (Fin 5 → (Y ⧸ L.range)) < finrank K X := by
    rw [Module.finrank_pi_fintype]
    simp [d,size]
  obtain ⟨x,hx,xn⟩ := w.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt small)
  have eq (v : X) (hv : v ∈ q.ker) : L (T v) = R v := by
    have mem : R v ∈ L.range := (Submodule.Quotient.mk_eq_zero _).mp (show L.range.mkQ (R v) = 0 from hv)
    obtain ⟨y,hy⟩ := mem
    change L (L.leftInverse (R v)) = R v
    rw [← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr li)]
  have good (j : ℕ) (hj : j < 5) : (T ^ j) x ∈ q.ker :=
    congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
  refine ⟨fun j => (T ^ j) x,orbit_full T x xn size q.ker good ?_,?_⟩
  · intro v hv vn c h
    exact nz v vn c (by rw [← eq v hv,h,map_smul])
  intro j hj
  dsimp only
  rw [pow_succ',Module.End.mul_apply]
  exact eq _ (good j hj)

end
end Rect33.Two

#print axioms Rect33.Two.chain

