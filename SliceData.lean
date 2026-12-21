module

public import PlaneBudget

@[expose] public section

/-! Two independent rows inside the projected row space. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

structure Independent (x y : P3 K) : Prop where
  nx : x ≠ 0
  out : y ∉ Submodule.span K {x}

omit [Fintype I] in
theorem Independent.combo {x y : P3 K} (h : Independent x y)
    (c d : K) (hn : c ≠ 0 ∨ d ≠ 0) : c • x + d • y ≠ 0 := by
  intro he
  by_cases hd : d = 0
  · rw [hd,zero_smul,add_zero] at he
    exact smul_ne_zero (hn.resolve_right (not_not.mpr hd)) h.nx he
  apply h.out
  apply (Submodule.smul_mem_iff _ hd).mp
  rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x)))

omit [Fintype I] in
theorem Independent.plane_dim {x y : P3 K} (h : Independent x y) :
    finrank K (plane x y) = 2 := by
  have eq : plane x y = Submodule.span K {x} ⊔ Submodule.span K {y} := by
    rw [← Submodule.span_union]
    rfl
  rw [eq,Submodule.finrank_sup_span_singleton h.out,finrank_span_singleton h.nx]

omit [Fintype I] in
theorem plane_rep {x y v : P3 K} (h : v ∈ plane x y) :
    ∃ c d : K, v = c • x + d • y := by
  have eq : plane x y = Submodule.span K {x} ⊔ Submodule.span K {y} := by
    rw [← Submodule.span_union]
    rfl
  rw [eq,Submodule.mem_sup] at h
  obtain ⟨_,hx,_,hy,rfl⟩ := h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨c,d,rfl⟩

variable (a : Square K I) (η : V K) (J : Chart K) (u v t : P3 K)

structure Slice : Prop where
  indep : Independent u v
  all : ∀ z : P3 K, ∃ c d r : K, z = c • u + d • v + r • t
  unit : ∀ i, word a η J t i ≠ 0

abbrev M2 := plane (word a η J u) (word a η J v)
abbrev D2 := conductor a.toCoefficients.gamma.range (M2 a η J u v)
abbrev A2 := M2 a η J u v * B0 a η
def omitted : Set I := {i | word a η J u i = 0 ∧ word a η J v i = 0}

theorem full_outside [Infinite K] (w : P3 K →ₗ[K] (I → K))
    (h1 : (1 : I → K) ∈ w.range) (h : Independent u v) :
    ∃ z ∉ plane u v, ∀ i, w z i ≠ 0 := by
  classical
  let F : Option I → Submodule K (P3 K)
    | none => plane u v
    | some i => ((LinearMap.proj i).comp w).ker
  have proper (i) : F i ≠ ⊤ := by
    intro he
    cases i with
    | none =>
      have hd := h.plane_dim
      rw [show plane u v = ⊤ from he,finrank_top,Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hd
      contradiction
    | some j =>
      obtain ⟨x,hx⟩ := h1
      have hz : w x j = 0 := show x ∈ F (some j) by rw [he]; trivial
      rw [hx,Pi.one_apply] at hz
      exact one_ne_zero hz
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F proper
  exact ⟨z,hz none,fun i => hz (some i)⟩

omit [Fintype I] in
theorem three_rep (h : Independent u v) (z : P3 K) (hz : z ∉ plane u v)
    (x : P3 K) : ∃ c d r : K, x = c • u + d • v + r • z := by
  have full : plane u v ⊔ Submodule.span K {z} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton hz,h.plane_dim,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hx : x ∈ plane u v ⊔ Submodule.span K {z} := by rw [full]; trivial
  obtain ⟨x₁,hx₁,x₂,hx₂,eq⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,d,hcd⟩ := plane_rep hx₁
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hx₂
  exact ⟨c,d,r,eq.symm.trans (congrArg₂ (· + ·) hcd hr.symm)⟩

theorem slice_exists [Infinite K] (h1 : (1 : I → K) ∈ M3 a η J) (h : Independent u v) :
    ∃ t, Slice a η J u v t := by
  obtain ⟨z,hz,hall⟩ := full_outside u v (word a η J) h1 h
  exact ⟨z,h,three_rep u v h z hz,hall⟩

theorem slice_span (h : Slice a η J u v t) :
    triple (word a η J t) (word a η J u) (word a η J v) = M3 a η J := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨t,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨v,rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨c,d,r,rfl⟩ := h.all x
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    let T := triple (word a η J t) (word a η J u) (word a η J v)
    have mem (i : Fin 3) : ![word a η J t,word a η J u,word a η J v] i ∈ T :=
      Submodule.subset_span (Set.mem_range_self i)
    exact T.add_mem (T.add_mem (T.smul_mem c (mem 1)) (T.smul_mem d (mem 2)))
      (T.smul_mem r (mem 0))

theorem omitted_same (h : Slice a η J u v t) (h1 : (1 : I → K) ∈ M3 a η J) :
    ∀ i ∈ omitted a η J u v, ∀ j ∈ omitted a η J u v, ∀ m ∈ M3 a η J, m i = m j := by
  have common (m : I → K) (hm : m ∈ M3 a η J) :
      ∃ r : K, ∀ i ∈ omitted a η J u v, m i = r * word a η J t i := by
    obtain ⟨x,rfl⟩ := hm
    obtain ⟨c,d,q,rfl⟩ := h.all x
    refine ⟨q,?_⟩
    rintro i ⟨hi,hj⟩
    rw [map_add,map_add,map_smul,map_smul,map_smul]
    simp only [Pi.add_apply,Pi.smul_apply,hi,hj,smul_eq_mul,mul_zero,zero_add]
  obtain ⟨r,hr⟩ := common 1 h1
  intro i hi j hj m hm
  have hr0 : r ≠ 0 := by
    intro he
    have hh := hr i hi
    rw [he,zero_mul,Pi.one_apply] at hh
    exact one_ne_zero hh
  have ht : word a η J t i = word a η J t j :=
    mul_left_cancel₀ hr0 ((hr i hi).symm.trans (hr j hj))
  obtain ⟨q,hq⟩ := common m hm
  rw [hq i hi,hq j hj,ht]

theorem plane_sub : M2 a η J u v ≤ M3 a η J := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|he
  · exact ⟨u,rfl⟩
  · rw [Set.mem_singleton_iff.mp he]; exact ⟨v,rfl⟩

theorem M2_dim (h : Independent u v) (hi : Function.Injective (word a η J)) :
    finrank K (M2 a η J u v) = 2 := by
  have he : M2 a η J u v = (plane u v).map (word a η J) := by
    rw [plane,Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
  rw [he,← (Submodule.equivMapOfInjective _ hi _).finrank_eq,h.plane_dim]

theorem plane_estimate (h : Slice a η J u v t) (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 37) (hz : finrank K (Z3 a η J) ≤ 6) :
    25 ≤ finrank K (A2 a η J u v) + finrank K (D2 a η J u v) ∧
    13 ≤ finrank K (A2 a η J u v) := by
  have ho : M3 a η J * B0 a η ≤ coordinateOrthogonal a.toCoefficients.gamma.range := by
    apply le_trans _ (a.restricted_product_le_orthogonal (coordinateHyperplane η))
    rw [mul_comm,mul_le_iff_le_conductor]
    exact (M_sub a η J).trans ((mul_le_iff_le_conductor _ _ _).mp (by rw [mul_comm]))
  have he := two_direction a.toCoefficients.gamma.range (B0 a η)
    (word a η J t) (word a η J u) (word a η J v) h.unit
    (by rw [slice_span a η J u v t h]; exact ho)
  have hb : finrank K (B0 a η) = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have hd := hyper_dim η fr.hη
      omega
    rw [B0,a.finrank_betaInto,hf,Fintype.card_fin]
  rw [slice_span a η J u v t h,a.finrank_range_gamma,Fintype.card_fin,hb,hr] at he
  change 2 * (4*4) + 3 * 12 ≤ 37 + finrank K (A2 a η J u v) +
    finrank K (D2 a η J u v) + finrank K (Z3 a η J) at he
  have hm := M2_dim a η J u v h.indep (word_injective a η J fr.hη (rows_inj J R fr.hR))
  have growth := coordinate_product_growth_of_noZeroDivisors (M2 a η J u v) (B0 a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun _ hx => fr.hnz _ (M_sub a η J (plane_sub a η J u v hx)))
  change finrank K (M2 a η J u v) + finrank K (B0 a η) ≤ finrank K (A2 a η J u v) + 1 at growth
  omega

end
end Rank38
