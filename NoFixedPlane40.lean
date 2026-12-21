module

public import Pole40

@[expose] public section

/-! Three parameter directions cannot evaluate onto one fixed plane over
an entire hyperplane. A pencil of additional rows has a singular member. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

theorem Physical.no_fixed_plane (P : Physical T) (p b c : V K) (bn : b ≠ 0)
    (ind : ¬ ∃ t : K, c = t • b)
    (van : ∀ h v, p ⬝ᵥ v = 0 → b ⬝ᵥ T h v = 0 ∧ c ⬝ᵥ T h v = 0) : False := by
  let M := coordinateHyperplane p
  have dm : 3 ≤ finrank K M := by
    by_cases pn : p = 0
    · have em : M = ⊤ := top_unique (fun x _ => by change p ⬝ᵥ x = 0;rw [pn,zero_dotProduct])
      rw [em,finrank_top]
      simp
    exact (Nat.add_right_cancel (hyper_dim p pn)).ge
  let _ : Nontrivial M := Module.nontrivial_of_finrank_pos ((by decide : 0 < 3).trans_le dm)
  let L := Submodule.span K {b} ⊔ Submodule.span K {c}
  have off : c ∉ Submodule.span K {b} := by
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    exact ind ⟨r,hr.symm⟩
  have dl : finrank K ↥L = 2 := by
    unfold L
    rw [Submodule.finrank_sup_span_singleton off,finrank_span_singleton bn]
  obtain ⟨Y,hy⟩ := Submodule.exists_isCompl L
  have dim := Submodule.finrank_sup_add_finrank_inf_eq L Y
  rw [hy.sup_eq_top,hy.inf_eq_bot,finrank_top,finrank_bot,dl,
    show finrank K (V K) = 4 by simp [V]] at dim
  let F : Y →ₗ[K] M →ₗ[K] Dual K H :=
    { toFun y := ((dotProductBilin K K y.val).compRight K).comp (T.flip.domRestrict M)
      map_add' := by
        intro y z
        apply LinearMap.ext
        intro v
        apply LinearMap.ext
        intro h
        exact add_dotProduct y.val z.val (T h v.val)
      map_smul' := by
        intro t y
        apply LinearMap.ext
        intro v
        apply LinearMap.ext
        intro h
        exact smul_dotProduct t y.val (T h v.val) }
  obtain ⟨y,yn,v,vn,z⟩ := some_singular (K:=K) (H:=Y) (X:=M) (Y:=Dual K H)
    F (by omega) (by rw [Subspace.dual_finrank_eq,P.dim];exact dm)
  let W := coordinateOrthogonal (T.flip v.val).range
  have into (x : V K) (hx : ∀ h, x ⬝ᵥ T h v.val = 0) : x ∈ W := by
    rintro _ ⟨h,rfl⟩
    exact (dotProduct_comm _ _).trans (hx h)
  have sub : L ≤ W := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (into b (fun h => (van h _ v.property).1)))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (into c (fun h => (van h _ v.property).2)))
  have upper : finrank K W ≤ 2 := by
    rw [show W = coordinateOrthogonal (T.flip v.val).range from rfl,finrank_coordinateOrthogonal,
      Fintype.card_fin]
    exact Nat.sub_le_sub_left (P.high _ (fun e => vn (Subtype.ext e))) 4
  have eq := Submodule.eq_of_le_of_finrank_le sub (upper.trans_eq dl.symm)
  have hit : y.val ∈ W := into _ (fun h => DFunLike.congr_fun z h)
  exact yn (Subtype.ext (Submodule.disjoint_def.mp hy.disjoint _ (eq.ge hit) y.property))

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Physical.no_fixed_plane
