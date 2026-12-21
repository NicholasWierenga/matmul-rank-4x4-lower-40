module

public import NoLine334

@[expose] public section

/-! Two independent second-conductor words cannot both kill a fixed
two-plane of rows, provided there are five physical symmetrizers. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K A F : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  (B : A →ₗ[K] P K →ₗ[K] S K →ₗ[K] F)
  (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
  (df : finrank K F = 2)

omit [IsAlgClosed K] in
theorem covolume (L : Submodule K (S K)) (dl : finrank K L = 2)
    (C : P K →ₗ[K] S K) (y : S K) (hy : y ∈ C.range) (yn : y ∉ L)
    (d : finrank K (L ⊔ C.range : Submodule K (S K)) ≤ 3) :
    2 ≤ finrank K (L.mkQ.comp C).ker := by
  have eq : L ⊔ Submodule.span K {y} = L ⊔ C.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) _
    rw [Submodule.finrank_sup_span_singleton yn,dl]
    exact d
  have sub : (L.mkQ.comp C).range ≤ Submodule.span K {L.mkQ y} := by
    rintro _ ⟨u,rfl⟩
    have h : C u ∈ L ⊔ Submodule.span K {y} := by
      rw [eq]
      exact (show C.range ≤ L ⊔ C.range from le_sup_right) ⟨u,rfl⟩
    obtain ⟨x,hx,z,hz,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [LinearMap.comp_apply,← he,map_add,map_smul,
      show L.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hx,zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have dim := (L.mkQ.comp C).finrank_range_add_finrank_ker
  have hi := Submodule.finrank_mono sub
  have ne : L.mkQ y ≠ 0 := fun h => yn ((Submodule.Quotient.mk_eq_zero L).mp h)
  rw [finrank_span_singleton ne] at hi
  rw [show finrank K (P K) = 3 by simp [P]] at dim
  omega

include nz df in
theorem kills_plane (X : Submodule K A) (dx : 2 ≤ finrank K X)
    (L : Submodule K (S K)) (dl : finrank K L = 2)
    (kill : ∀ z ∈ X, ∀ u, L ≤ (B z u).ker)
    (C : P K →ₗ[K] S K) (hc : C ∈ jointSymmetrizer B) : C.range ≤ L := by
  by_contra hn
  obtain ⟨y,hy,yn⟩ := Set.not_subset.mp hn
  let Q := L ⊔ C.range
  have low : 3 ≤ finrank K Q := by
    have h : L < Q := lt_of_le_of_ne le_sup_left (by
      intro e
      apply yn
      rw [e]
      exact (show C.range ≤ Q from le_sup_right) hy)
    have l := Submodule.finrank_lt_finrank_of_lt h
    omega
  let U := (L.mkQ.comp C).ker
  have pos : 1 ≤ finrank K U := by
    have r := (L.mkQ.comp C).range.finrank_le
    have d := (L.mkQ.comp C).finrank_range_add_finrank_ker
    rw [Submodule.finrank_quotient,show finrank K (S K) = 4 by simp [S],dl] at r
    rw [show finrank K (P K) = 3 by simp [P]] at d
    unfold U
    omega
  let W : Submodule K (S K →ₗ[K] F) := ⨅ x : Q, (LinearMap.applyₗ x.val).ker
  have cap : finrank K W ≤ (4-finrank K Q)*2 := by
    let _ : AddCommGroup W := Submodule.addCommGroup (R := K) (M := S K →ₗ[K] F) _
    have killed (g : W) : Q ≤ g.val.ker :=
      fun v hv => (Submodule.mem_iInf _).mp g.property ⟨v,hv⟩
    have c := finrank_le_annihilator_capacity (K := K) (V := S K) (W := F) (Z := ↥W)
      Q ⊤ W.subtype W.subtype_injective (fun _ => le_top) killed
    rw [finrank_top,df,show finrank K (S K) = 4 by simp [S]] at c
    exact c
  have into (z : X) (u : U) : B z.val u.val ∈ W := by
    have mem : C u.val ∈ L := (Submodule.Quotient.mk_eq_zero L).mp u.property
    have h : Q ≤ (B z.val u.val).ker := by
      apply sup_le (kill _ z.property _)
      rintro _ ⟨v,rfl⟩
      rw [LinearMap.mem_ker,hc z.val u.val v]
      exact kill _ z.property _ mem
    exact (Submodule.mem_iInf _).mpr fun x => h x.property
  let G : X →ₗ[K] U →ₗ[K] W :=
    { toFun z := ((B z.val).domRestrict U).codRestrict W (into z)
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (map_add B z.val w.val) u.val
      map_smul' := by
        intro c z
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (map_smul B c z.val) u.val }
  have gn (z : X) (u : U) (h : G z u = 0) : z = 0 ∨ u = 0 := by
    rcases nz z.val u.val (congrArg Subtype.val h) with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  obtain ⟨u,hu,un⟩ := U.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  have inj : Function.Injective (G.flip ⟨u,hu⟩) := by
    intro z w e
    apply sub_eq_zero.mp
    exact (gn (z-w) ⟨u,hu⟩ (by
      change G z _ = G w _ at e
      rw [map_sub,LinearMap.sub_apply,e,sub_self])).resolve_right
        (fun h => un (congrArg Subtype.val h))
  have hi := LinearMap.finrank_le_finrank_of_injective inj
  have eq : finrank K X = finrank K W := by omega
  let _ : Nontrivial X := finrank_pos_iff.mp (by omega : 0 < finrank K X)
  have small := finrank_right_le_one_of_nonsingular_bilinear eq G gn
  have big : 2 ≤ finrank K U := covolume L dl C y hy yn (by change finrank K Q ≤ 3; omega)
  omega

end
end Rank334

#print axioms Rank334.kills_plane
