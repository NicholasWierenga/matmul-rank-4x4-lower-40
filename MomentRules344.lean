module

public import PolyMom344

@[expose] public section

/-! All six-term parametrizations agreeing at more than ten
distinguished positions impose the same adjacent-minor equations. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {X : Code K I} {r : Sequence K I} {p q : Reader K I} {S : Set I}

def minors (r : Sequence K I) (p : Reader K I) :=
  ∀ j k : ℕ, j < 5 → k < 5 → agrees p (r (j+1)) (r k) (r j) (r (k+1))

omit [Fintype I] in
theorem Moments.minors {t : K} (e : Moments r p t) : minors r p := by
  intro j k hj hk
  unfold agrees
  rw [e.2 (j+1) (by omega),e.2 (k+1) (by omega),
    e.2 j (by omega),e.2 k (by omega),pow_succ,pow_succ]
  ring

theorem same_minors {s : Sequence K I}
    (r₀ : Chart X S r) (s₀ : Chart X S s) (sep : distinguishes X S)
    (size : 11 ≤ S.ncard) (e : ∃ t, Moments s p t) : minors r p := by
  obtain ⟨t,ht⟩ := e
  intro j k hj hk
  refine extend_minor (J:=↥S) (by rw [Set.fintypeCard_eq_ncard];exact size) s₀.span
    (fun i => LinearMap.proj i.val) (fun i => s₀.coords _ i.property)
    (fun x y ne => sep _ x.property _ y.property (fun e => ne (Subtype.ext e)))
    (term_mem r₀.span _ (by omega)) (term_mem r₀.span _ (by omega))
    (term_mem r₀.span _ (by omega)) (term_mem r₀.span _ (by omega)) ?_ ht
  intro i
  obtain ⟨_,m⟩ := r₀.coords _ i.property
  exact m.minors _ _ hj hk

omit [Fintype I] in
theorem finite_point (m : minors r p) (ne : p (r 0) ≠ 0) :
    ∃ t, Moments r p t := by
  refine ⟨p (r 1) / p (r 0),ne,?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc,← mul_div_assoc,eq_div_iff ne,← ih (by omega)]
    exact m j 0 (by omega) (by decide)

omit [Fintype I] in
theorem last_point (m : minors r p) (zero : p (r 0) = 0) :
    ∀ j : ℕ, j < 5 → p (r j) = 0 := by
  intro j hj
  induction j with
  | zero => exact zero
  | succ j ih =>
    have h := m j (j+1) (by omega) hj
    unfold agrees at h
    rw [ih (by omega),zero_mul] at h
    exact (mul_eq_zero.mp h).elim id id

omit [Fintype I] in
theorem unique_last (span : Spans X r) (a : minors r p) (b : minors r q)
    (e : p (r 0) = 0) (f : q (r 0) = 0)
    (live : ∃ x ∈ X, p x ≠ 0) (sep : different X p q) : False := by
  have ap := last_point a e
  have bq := last_point b f
  have pn : p (r 5) ≠ 0 := by
    intro z
    have sub : X ≤ p.ker := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change p (r j) = 0
      change j < 6 at hj
      by_cases h : j = 5
      · rw [h,z]
      exact ap j (by omega)
    obtain ⟨x,hx,ne⟩ := live
    exact ne (sub hx)
  have sub : X ≤ (p (r 5) • q - q (r 5) • p).ker := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change p (r 5)*q (r j) - q (r 5)*p (r j) = 0
    change j < 6 at hj
    by_cases h : j = 5
    · rw [h,mul_comm,sub_self]
    rw [ap j (by omega),bq j (by omega),mul_zero,mul_zero,sub_self]
  obtain ⟨x,hx,off,nz⟩ := sep
  have h : p (r 5)*q x - q (r 5)*p x = 0 := sub hx
  rw [off,mul_zero,sub_zero] at h
  exact mul_ne_zero pn nz h

end
end Rect33.Two

#print axioms Rect33.Two.same_minors
#print axioms Rect33.Two.unique_last

