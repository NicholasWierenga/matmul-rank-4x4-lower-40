module

public import Rank38

@[expose] public section

/-! A subspace growing by just one dimension under a linear
operator contains a long orbit. A second growth step then suffices
to recover the full weighted polynomial space. -/
namespace Rank39
open Module
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (T : X →ₗ[K] X) (A : Submodule K X)

abbrev grow := A ⊔ A.map T
abbrev trim := A ⊓ A.comap T

omit [FiniteDimensional K X] in
theorem trim_sub : grow T (trim T A) ≤ A := by
  apply sup_le inf_le_left
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2

omit [FiniteDimensional K X] in
theorem grow_mono {A B : Submodule K X} (h : A ≤ B) : grow T A ≤ grow T B :=
  sup_le_sup h (Submodule.map_mono h)

theorem orbit_step : finrank K A + finrank K A ≤
    finrank K (grow T A) + finrank K (trim T A) := by
  let F : (↥A × ↥A) →ₗ[K] X := (A.subtype.comp (LinearMap.fst K A A)) +
    (T.comp (A.subtype.comp (LinearMap.snd K A A)))
  have r : F.range ≤ grow T A := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left x.property)
      (Submodule.mem_sup_right ⟨_,y.property,rfl⟩)
  let G := (A.subtype.comp (LinearMap.snd K A A)).domRestrict F.ker
  have sub : G.range ≤ trim T A := by
    rintro _ ⟨x,rfl⟩
    have eq : x.val.1.val + T x.val.2.val = 0 := x.property
    exact ⟨x.val.2.property,show T x.val.2.val ∈ A by
      rw [eq_neg_of_add_eq_zero_right eq]; exact A.neg_mem x.val.1.property⟩
  have hi : Function.Injective G := by
    intro x y he
    have snd : x.val.2.val = y.val.2.val := he
    have h1 : x.val.1.val + T x.val.2.val = 0 := x.property
    have h2 : y.val.1.val + T y.val.2.val = 0 := y.property
    rw [snd] at h1
    exact Subtype.ext (Prod.ext (Subtype.ext (add_right_cancel (h1.trans h2.symm))) (Subtype.ext snd))
  have dim := F.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at dim
  have hk := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi] at hk
  exact dim.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono r) hk)

def orbit (x : X) : ℕ → Submodule K X
  | 0 => Submodule.span K {x}
  | n+1 => grow T (orbit x n)

theorem long_orbit (n : ℕ) (hd : n < finrank K A)
    (hg : finrank K (grow T A) ≤ finrank K A + 1) :
    ∃ x : X, x ≠ 0 ∧ orbit T x n ≤ A := by
  induction n generalizing A with
  | zero =>
    have h : A ≠ ⊥ := fun e => by rw [e,finrank_bot] at hd;omega
    obtain ⟨x,hx,h0⟩ := A.ne_bot_iff.mp h
    exact ⟨x,h0,(Submodule.span_singleton_le_iff_mem _ _).mpr hx⟩
  | succ n ih =>
    have step := orbit_step T A
    have sub := trim_sub T A
    have size := Submodule.finrank_mono sub
    obtain ⟨x,hx,le⟩ := ih (trim T A) (by omega) (by omega)
    exact ⟨x,hx,(grow_mono T le).trans sub⟩

theorem orbit_lower (B : Submodule K X) (x : X) (hx : x ≠ 0)
    (strict : ∀ A : Submodule K X, A ≤ B → A ≠ ⊥ → A < grow T A)
    (n : ℕ) (le : orbit T x n ≤ B) : n+1 ≤ finrank K (orbit T x n) := by
  induction n with
  | zero => rw [orbit,finrank_span_singleton hx]
  | succ n ih =>
    rw [orbit] at le ⊢
    have sub : orbit T x n ≤ B := le_sup_left.trans le
    have low := ih sub
    have hn : orbit T x n ≠ ⊥ := fun e => by rw [e,finrank_bot] at low;omega
    have hi := Submodule.finrank_lt_finrank_of_lt (strict _ sub hn)
    omega

theorem extremal_orbit (B : Submodule K X)
    (ha : finrank K A = 10) (hb : finrank K B = 12)
    (sub : grow T (grow T A) ≤ B)
    (strict : ∀ A : Submodule K X, A ≤ B → A ≠ ⊥ → A < grow T A) :
    ∃ x : X, orbit T x 11 = B := by
  have ag : grow T A ≤ B := le_sup_left.trans sub
  have an : grow T A ≠ ⊥ := by
    intro e
    have h := Submodule.finrank_mono (show A ≤ grow T A from le_sup_left)
    rw [ha,e,finrank_bot] at h
    omega
  have high := Submodule.finrank_mono sub
  have hi := Submodule.finrank_lt_finrank_of_lt (strict _ ag an)
  obtain ⟨x,hx,le⟩ := long_orbit T A 9 (by omega) (by omega)
  have inc : orbit T x 11 ≤ B := (grow_mono T (grow_mono T le)).trans sub
  have lower := orbit_lower T B x hx strict 11 inc
  exact ⟨x,Submodule.eq_of_le_of_finrank_le inc (by omega)⟩

end
end Rank39
