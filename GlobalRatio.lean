module

public import FixedRatio

@[expose] public section

/-! Rank bound on the corrected, global linear map. -/

namespace DefectRatio
open Module
noncomputable section
variable {K W S E : Type*} [Field K]
  [AddCommGroup W] [Module K W] [AddCommGroup S] [Module K S]
  [AddCommGroup E] [Module K E]

variable {A M L : W →ₗ[K] E} {a : W} {B : W →ₗ[K] S →ₗ[K] E}

/-- A family of transverse three-dimensional slices through the
anchor which can avoid each individual direction off that line. -/
def Rich (B : W →ₗ[K] S →ₗ[K] E) (a : W) : Prop :=
  ∀ v : W, v ∉ Submodule.span K {a} →
    ∃ U : Submodule K W, ∃ ha : a ∈ U, v ∉ U ∧ finrank K U = 3 ∧
      Nonempty (Slice (B.domRestrict U) (⟨a,ha⟩ : U))

variable [Infinite K] [FiniteDimensional K W]

theorem second_point (rich : Rich B a) (ma : M a = 0) (an : A a ∉ (B a).range)
    (gen : ∀ v, Set.Finite {t : K | ¬ Linked (B (a+t • v)) (A (a+t • v)) (M (a+t • v))})
    {v : W} (out : v ∉ Submodule.span K {a}) :
    ∃ w : W, M w = 0 ∧ w ∉ Submodule.span K {a} ∧
      v ∉ (Submodule.span K {a} ⊔ Submodule.span K {w} : Submodule K W) := by
  obtain ⟨U,ha,nv,dim,⟨G⟩⟩ := rich v out
  obtain ⟨w,hw,notin⟩ := G.extra_kernel (M:=M.domRestrict U) (A:=A.domRestrict U)
    dim ma an (fun y => gen y.val)
  refine ⟨w.val,hw,?_,?_⟩
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    exact notin (Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext hc⟩)
  · intro h
    apply nv
    exact (show Submodule.span K {a} ⊔ Submodule.span K {w.val} ≤ U from
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr w.property)) h

theorem global_rank (dim : finrank K W = 4)
    (rich : Rich B a) (ma : M a = 0) (an : A a ∉ (B a).range)
    (gen : ∀ v, Set.Finite {t : K | ¬ Linked (B (a+t • v)) (A (a+t • v)) (M (a+t • v))}) :
    finrank K M.range ≤ 1 := by
  have na : a ≠ 0 := fun e => an ⟨0, by rw [e,map_zero,map_zero]⟩
  have proper : Submodule.span K {a} ≠ ⊤ := by
    intro h
    have d := finrank_span_singleton (K:=K) na
    rw [h,finrank_top,dim] at d
    contradiction
  have missing : ¬ (⊤ : Submodule K W) ≤ Submodule.span K {a} := fun h => proper (top_unique h)
  obtain ⟨u,_,hu⟩ := Set.not_subset.mp missing
  obtain ⟨v,mv,hv,_⟩ := second_point rich ma an gen hu
  obtain ⟨w,mw,hw,h⟩ := second_point rich ma an gen hv
  have sub : (Submodule.span K {a} ⊔ Submodule.span K {w}) ⊔ Submodule.span K {v} ≤ M.ker := by
    apply sup_le
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ma)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr mw)
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr mv
  have low := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton h,Submodule.finrank_sup_span_singleton hw,
    finrank_span_singleton na] at low
  have eq := M.finrank_range_add_finrank_ker
  omega

omit [Infinite K] [FiniteDimensional K W] in
theorem fit_anchor (an : A a ∉ (B a).range) (h : Linked (B a) (A a) (L a)) :
    ∃ l : K, ∃ s : S, L a = l • A a + B a s := by
  obtain ⟨c,d,nz,sub⟩ := h
  have dn : d ≠ 0 := by
    intro hd
    have cn : c ≠ 0 := nz.resolve_right (not_not.mpr hd)
    rw [hd,zero_smul,add_zero] at sub
    exact an ((Submodule.smul_mem_iff _ cn).mp sub)
  have mem := (B a).range.smul_mem d⁻¹ sub
  rw [smul_add,smul_smul,inv_smul_smul₀ dn] at mem
  obtain ⟨s,hs⟩ := mem
  exact ⟨-(d⁻¹*c),s, by rw [hs,neg_smul,neg_add_cancel_left]⟩

/-- Fixed coefficients at one anchor correct the entire linear map
up to a map of rank at most one. -/
theorem corrected_rank (dim : finrank K W = 4)
    (rich : Rich B a) (an : A a ∉ (B a).range)
    (atA : Linked (B a) (A a) (L a))
    (gen : ∀ v, Set.Finite {t : K | ¬ Linked (B (a+t • v)) (A (a+t • v)) (L (a+t • v))}) :
    ∃ l : K, ∃ s : S, L a = l • A a + B a s ∧
      finrank K (L - l • A - B.flip s).range ≤ 1 := by
  obtain ⟨l,s,eq⟩ := fit_anchor an atA
  refine ⟨l,s,eq,global_rank dim rich ?_ an ?_⟩
  · change L a - l • A a - B a s = 0
    rw [eq,add_sub_cancel_left,sub_self]
  intro v
  apply (gen v).subset
  intro t ht linked
  exact ht (linked.adjust l s)

end
end DefectRatio
#print axioms DefectRatio.corrected_rank
