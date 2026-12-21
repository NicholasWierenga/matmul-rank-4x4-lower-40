module

public import Geometry
public import MMRank.RestrictedRankBudget

@[expose] public section

/-! Only the equal-dimension pencil lemma over an algebraically closed
field is needed. In particular we avoid an intersection theorem for the
variety of singular three by four matrices. -/
namespace Projection44
open MMRank Module Rank344
noncomputable section

variable {K U S V F Z : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup F] [Module K F]
  [AddCommGroup Z] [Module K Z]

theorem small_injective [IsAlgClosed K] (hu : finrank K U = 3)
    (H : Submodule K V) (hd : finrank K H ≤ 3) (Y : Submodule K (U →ₗ[K] V))
    (hy : ∀ T ∈ Y, ∀ u, T u ∈ H)
    (hn : ∀ T ∈ Y, ∀ u, u ≠ 0 → T u = 0 → T = 0) :
    finrank K Y ≤ 1 := by
  by_cases hz : Y = ⊥
  · rw [hz,finrank_bot]; decide
  let : Nontrivial U := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K U)
  obtain ⟨T,hT,ht⟩ := Y.ne_bot_iff.mp hz
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u h
    exact by_contra (fun hn' => ht (hn T hT u hn' h))
  have le : T.range ≤ H := by rintro _ ⟨u,rfl⟩; exact hy T hT u
  have hb := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj hi] at hb
  let g : Y →ₗ[K] U →ₗ[K] H :=
    { toFun T := T.val.codRestrict H (hy _ T.property)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  apply finrank_right_le_one_of_nonsingular_bilinear (show finrank K U = finrank K H by omega)
    g.flip
  intro x A h
  by_cases he : x = 0
  · exact Or.inl he
  exact Or.inr (Subtype.ext (hn _ A.property x he (congrArg Subtype.val h)))

theorem pencil_no_singular [IsAlgClosed K] (hu : finrank K U = 3)
    (hs : finrank K S = 4)
    (H : Submodule K (U →ₗ[K] S)) (Y : Submodule K (U →ₗ[K] U →ₗ[K] S))
    (hy : ∀ T ∈ Y, ∀ u, T u ∈ H)
    (sym : ∀ T ∈ Y, ∀ u v, T u v = T v u)
    (hn : ∀ C ∈ H, ∀ u, u ≠ 0 → C u = 0 → C = 0) :
    finrank K Y ≤ 1 := by
  apply small_injective hu H (high_rank_bound hu hs hn) Y hy
  intro T ht u hu0 hz
  apply LinearMap.ext
  intro v
  exact hn _ (hy T ht v) u hu0 (by rw [sym T ht v u,hz]; rfl)

theorem one_singular_line (hu : finrank K U = 3)
    (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F)
    (cap : ∀ u : U, u ≠ 0 → finrank K (blocked B u) ≤ 1)
    (free : ∀ L : Submodule K S, finrank K L = 1 → ¬∀ u : U, L ≤ blocked B u)
    (H : Submodule K (U →ₗ[K] S)) (hsym : H ≤ jointSymmetrizer B)
    (X : U →ₗ[K] S) (hx : X ∈ H) (hr : finrank K X.range = 1) :
    ∀ C ∈ H, ∀ u, u ≠ 0 → C u = 0 → C ∈ Submodule.span K {X} := by
  obtain ⟨v,hv⟩ := not_forall.mp (free _ hr)
  have nv : v ≠ 0 := by
    intro he
    apply hv
    intro s _
    apply mem_blocked.mpr
    intro z
    simp [he]
  have nx : X v ≠ 0 := fun e => hv (range_blocked (hsym hx) e)
  have eq : Submodule.span K {X v} = X.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v,rfl⟩
    · rw [hr,finrank_span_singleton nx]
  have singular (C : U →ₗ[K] S) (hc : C ∈ H) (hn : C ≠ 0) (u : U)
      (hu' : u ≠ 0) (hz : C u = 0) : X.range = C.range :=
    same_line hu cap (hsym hx) (hsym hc) hr (singular_line cap (hsym hc) hn hu' hz).2
  intro C hc u hu' hz
  by_cases h : C = 0
  · rw [h]; exact Submodule.zero_mem _
  have hm : C v ∈ Submodule.span K {X v} := by
    rw [eq,singular C hc h u hu' hz]
    exact ⟨v,rfl⟩
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp hm
  have hd : C - c • X ∈ H := H.sub_mem hc (H.smul_mem c hx)
  have hzero : (C - c • X) v = 0 := by simp [he]
  have hsub : C - c • X = 0 := by
    by_contra hne
    apply hv
    rw [singular _ hd hne v nv hzero]
    exact range_blocked (hsym hd) hzero
  exact Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp hsub).symm⟩

omit [FiniteDimensional K S] in
theorem crosses_line (hu : finrank K U = 3)
    (H : Submodule K (U →ₗ[K] S))
    (X : U →ₗ[K] S) (hx : X ≠ 0) (hr : finrank K X.range = 1)
    (hs : ∀ C ∈ H, ∀ u, u ≠ 0 → C u = 0 → C ∈ Submodule.span K {X})
    (T : U →ₗ[K] U →ₗ[K] S) (ht : ∀ u, T u ∈ H)
    (sym : ∀ u v, T u v = T v u)
    (u : U) (hu0 : u ≠ 0) (hm : T u ∈ Submodule.span K {X}) :
    ∀ v, T v ∈ Submodule.span K {X} := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have sub : (T.domRestrict X.ker).range ≤ Submodule.span K {X} := by
    rintro _ ⟨v,rfl⟩
    apply hs _ (ht v.val) u hu0
    rw [sym,← hc,LinearMap.smul_apply,LinearMap.mem_ker.mp v.property,smul_zero]
  have he := Submodule.finrank_mono sub
  rw [finrank_span_singleton hx] at he
  have hker : (T.domRestrict X.ker).ker ≠ ⊥ := by
    intro h
    have hd := (T.domRestrict X.ker).finrank_range_add_finrank_ker
    rw [h,finrank_bot] at hd
    have hk := X.finrank_range_add_finrank_ker
    omega
  obtain ⟨x,hx',hn⟩ := Submodule.ne_bot_iff _ |>.mp hker
  have hz : T x.val = 0 := hx'
  intro v
  exact hs _ (ht v) x.val (fun h => hn (Subtype.ext h)) (by rw [sym,hz]; rfl)

theorem pencil_one_line [IsAlgClosed K] (hu : finrank K U = 3)
    (H : Submodule K (U →ₗ[K] S)) (hb : finrank K H ≤ 4)
    (X : U →ₗ[K] S) (hx : X ≠ 0) (hm : X ∈ H) (hr : finrank K X.range = 1)
    (hs : ∀ C ∈ H, ∀ u, u ≠ 0 → C u = 0 → C ∈ Submodule.span K {X})
    (Y : Submodule K (U →ₗ[K] U →ₗ[K] S))
    (hy : ∀ T ∈ Y, ∀ u, T u ∈ H)
    (sym : ∀ T ∈ Y, ∀ u v, T u v = T v u) :
    finrank K Y ≤ 2 := by
  let L := Submodule.span K {X}
  let q := L.mkQ
  let g : Y →ₗ[K] U →ₗ[K] ((U →ₗ[K] S) ⧸ L) :=
    { toFun T := q.comp T.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hl : finrank K L = 1 := finrank_span_singleton hx
  have dim : finrank K (H.map q) ≤ 3 := by
    have h := finrank_map_add_le_of_le_ker q H L
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) (le_of_eq L.ker_mkQ.symm)
    omega
  have r : finrank K g.range ≤ 1 := by
    apply small_injective hu _ dim g.range
    · rintro _ ⟨T,rfl⟩ u
      exact ⟨T.val u,hy _ T.property u,rfl⟩
    · rintro _ ⟨T,rfl⟩ u hu0 hz
      have h : T.val u ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hz
      apply LinearMap.ext
      intro v
      exact (Submodule.Quotient.mk_eq_zero L).mpr
        (crosses_line hu H X hx hr hs _ (hy _ T.property) (sym _ T.property) u hu0 h v)
  have ex : ∃ u, X u ≠ 0 := by
    by_contra! h
    exact hx (LinearMap.ext h)
  obtain ⟨u,hu'⟩ := ex
  let ev : g.ker →ₗ[K] U →ₗ[K] S :=
    (LinearMap.applyₗ u).comp (Y.subtype.comp g.ker.subtype)
  have line (T : g.ker) (v : U) : T.val.val v ∈ L :=
    (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp T.property) v)
  have hi : Function.Injective ev := by
    intro T A h
    have hz : T.val.val u = A.val.val u := h
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line T v)
    obtain ⟨e,he⟩ := Submodule.mem_span_singleton.mp (line A v)
    have eq : c = e := by
      apply smul_left_injective K hu'
      change (c • X) u = (e • X) u
      rw [hc,he,
        sym _ T.val.property v u,sym _ A.val.property v u,hz]
    change T.val.val v = A.val.val v
    rw [← hc,← he,eq]
  have sub : ev.range ≤ L := by rintro _ ⟨T,rfl⟩; exact line T u
  have hd := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hi,hl] at hd
  have ht := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥Y)
    (V₂ := U →ₗ[K] ((U →ₗ[K] S) ⧸ L)) g
  omega

end
end Projection44
