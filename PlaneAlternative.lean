module

public import PlaneImage

@[expose] public section

/-! If no two kernels are complementary, a sum of two distinct
kernels gives the same three-dimensional preimage of a line at
every nonzero argument. -/
namespace Square39
open Module Rank38
noncomputable section
variable {K U S T : Type*} [Field K]
  [AddCommGroup U] [Module K U] [Nontrivial U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

variable (P : U →ₗ[K] S →ₗ[K] T) (ds : finrank K S = 4)
variable (dk : ∀ u : U, u ≠ 0 → finrank K (P u).ker = 2)
variable (free : ∀ s : S, (∀ u, P u s = 0) → s = 0)

include dk free in
omit [Nontrivial U] [FiniteDimensional K T] in
theorem kernel_image (narrow : ∀ u, u ≠ 0 → ∀ v, finrank K ((P v).domRestrict (P u).ker).range ≤ 1)
    (u : U) (un : u ≠ 0) :
    ∃ Y : Submodule K T, finrank K Y = 1 ∧ ∀ v, ∀ s ∈ (P u).ker, P v s ∈ Y := by
  let L := (P u).ker
  let R : U →ₗ[K] L →ₗ[K] T :=
    { toFun := fun v => (P v).domRestrict L
      map_add' := by intros;rw [map_add];rfl
      map_smul' := by intros;rw [map_smul];rfl }
  obtain ⟨Y,hy,all⟩ := rank_one_image R (dk _ un).ge (narrow u un)
    (fun s h => Subtype.ext (free s.val h))
  exact ⟨Y,hy,fun v s hs => all v ⟨⟨s,hs⟩,rfl⟩⟩

include ds dk free in
theorem plane_alternative [Infinite K] :
    (∃ Y : Submodule K T, finrank K Y = 2 ∧ ∀ u, (P u).range ≤ Y) ∨
    (∃ Y : Submodule K T, finrank K Y = 1 ∧ ∃ L : Submodule K S, finrank K L = 3 ∧
      ∀ u, u ≠ 0 → Y.comap (P u) = L) := by
  by_cases narrow : ∀ u, u ≠ 0 → ∀ v, finrank K ((P v).domRestrict (P u).ker).range ≤ 1
  case neg =>
    push Not at narrow
    obtain ⟨u,un,v,h⟩ := narrow
    exact Or.inl ⟨_,plane_range_size _ ds dk u un,plane_image _ ds dk u un v h⟩
  right
  obtain ⟨u,un⟩ := exists_ne (0 : U)
  have kn : (P u).ker ≠ ⊥ := fun e => by have := dk u un;rw [e,finrank_bot] at this;omega
  obtain ⟨s,hs,sn⟩ := (P u).ker.ne_bot_iff.mp kn
  obtain ⟨v,hv⟩ := not_forall.mp (mt (free s) sn)
  have vn : v ≠ 0 := fun h => hv (by rw [h,map_zero];rfl)
  obtain ⟨Y,dy,y⟩ := kernel_image _ dk free narrow u un
  obtain ⟨W,dw,w⟩ := kernel_image _ dk free narrow v vn
  have common : Y = W := by
    let Q := (P v).domRestrict (P u).ker
    have dn : Q.ker ≠ ⊥ := by
      intro e
      have h := Q.finrank_range_add_finrank_ker
      rw [e,finrank_bot,dk u un] at h
      have hi : finrank K Q.range ≤ 1 := narrow _ un _
      omega
    obtain ⟨t,ht,tn⟩ := Q.ker.ne_bot_iff.mp dn
    obtain ⟨r,rn⟩ := not_forall.mp (mt (free t.val) (fun h => tn (Subtype.ext h)))
    have hi : 1 ≤ finrank K ↥(Y ⊓ W : Submodule K T) :=
      Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
        ⟨_,⟨y r _ t.property,w r _ ht⟩,rn⟩)
    exact (Submodule.eq_of_le_of_finrank_le inf_le_left (dy.le.trans hi)).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_right (dw.le.trans hi))
  subst W
  let L := (P u).ker ⊔ (P v).ker
  have lower : 3 ≤ finrank K L := by
    have lt : (P v).ker < L := lt_of_le_not_ge le_sup_right (fun h =>
      hv (h (Submodule.mem_sup_left hs)))
    have h := Submodule.finrank_lt_finrank_of_lt lt
    rw [dk v vn] at h
    exact h
  have le (r : U) : L ≤ Y.comap (P r) := sup_le (fun _ ht => y r _ ht) (fun _ ht => w r _ ht)
  have cap (r : U) (rn : r ≠ 0) : finrank K (Y.comap (P r)) ≤ 3 := by
    have proper : Y.comap (P r) ≠ ⊤ := by
      intro e
      have sub : (P r).range ≤ Y := by rintro _ ⟨x,rfl⟩;exact (show x ∈ Y.comap (P r) by rw [e];trivial)
      have h := Submodule.finrank_mono sub
      rw [plane_range_size _ ds dk r rn,dy] at h
      omega
    have hs := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top,ds] at hs
    omega
  exact ⟨Y,dy,L,le_antisymm ((Submodule.finrank_mono (le u)).trans (cap u un)) lower,
    fun r rn => (Submodule.eq_of_le_of_finrank_le (le r) ((cap r rn).trans lower)).symm⟩

end
end Square39
