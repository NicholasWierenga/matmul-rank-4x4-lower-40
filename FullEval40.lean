module

public import OneCorrection40

@[expose] public section

/-! Two independent full words require at least two physical maps. Some row evaluates the physical space with rank at least two. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio
variable {D : Submodule K (Maps K)}

theorem eval_one (p : Prepared a η) (dim : 2 ≤ finrank K (fullZ a η))
    (rn : r ≠ 0) : 1 ≤ finrank K (evalAt (fullMaps a η) r).range := by
  let L := coordinateOrthogonal (evalAt (fullMaps a η) r).range
  obtain ⟨u,hu⟩ := unit_row p
  have live : Live a η u := fun i => by rw [hu];exact one_ne_zero
  have hi := occupied p (fullZ a η) rn live
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ r))
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ u))
    L (fun z hz x hx => blocked_matrix (fun y => hx _ ⟨⟨_,full_in hz y⟩,rfl⟩))
  unfold L at hi
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact (show ∀ d m : ℕ, 2 ≤ d → d ≤ (4-(4-m))*3 → 1 ≤ m by omega) _ _ dim hi

theorem full_two (p : Prepared a η) (thin : Thin a η)
    (dim : 2 ≤ finrank K (fullZ a η)) : 2 ≤ finrank K (fullMaps a η) := by
  by_contra! small
  let _ : Nontrivial (fullZ a η) := Module.nontrivial_of_finrank_pos (show 0 < finrank K (fullZ a η) by omega)
  obtain ⟨z,nz⟩ := exists_ne (0 : fullZ a η)
  obtain ⟨b,nb⟩ := not_forall.mp (mt (realize_faithful a η p z) nz)
  let D := actual a η z b
  have dn : D ≠ 0 := nb
  have d : fullColumn a η D := actual_column a η z b
  have inc : Submodule.span K {D} ≤ fullMaps a η :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (full_in z.property b)
  have eq := Submodule.eq_of_le_of_finrank_le inc
    ((Nat.le_of_lt_succ small).trans_eq (finrank_span_singleton dn).symm)
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra un
    have le : (evalAt (fullMaps a η) u).range ≤ ⊥ := by
      rintro _ ⟨F,rfl⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge F.property)
      change F.val u = 0
      rw [← hc,LinearMap.smul_apply,hu,smul_zero]
    have low := (eval_one p dim un).trans (Submodule.finrank_mono le)
    rw [finrank_bot] at low
    contradiction
  have ex : Nonempty (Factor a η) := by
  
    obtain ⟨r,rn⟩ := exists_ne (0 : V K)
    obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ (show D r ≠ 0 from
      fun h => rn (inj (h.trans (map_zero _).symm)))
    let T := responseRow a η r s
    have eq (z : fullZ a η) (u : V K) : realize a η z u = vecMulVec (D u) (T z).val := by
      apply Rank38.matrix_ext
      intro x
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
        (eq.ge (full_in z.property x))
      have act (w : V K) : realize a η z w *ᵥ x = c • D w := (DFunLike.congr_fun hc w).symm
      have e : (T z).val ⬝ᵥ x = c := by
        change (s ᵥ* realize a η z r) ⬝ᵥ x = c
        rw [← dotProduct_mulVec,act,dotProduct_smul,hs,smul_eq_mul,mul_one]
      rw [act,vecMulVec_mulVec,op_smul_eq_smul,e]
    refine ⟨⟨D,d,inj,T,?_,eq⟩⟩
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    apply realize_faithful _ _ p z
    intro x
    apply LinearMap.ext
    intro v
    change realize a η z v *ᵥ x = 0
    rw [eq,hz,Submodule.coe_zero,vecMulVec_zero,zero_mulVec]
  obtain ⟨F⟩ := ex
  exact (by decide : ¬ (2:ℕ) ≤ 1) (dim.trans (F.thin_cap p thin))

omit [Fintype I] in
theorem some_eval (two : 2 ≤ finrank K D) (three : finrank K D ≤ 3)
    (pos : ∀ r, r ≠ 0 → 1 ≤ finrank K (evalAt D r).range) :
    ∃ r, 2 ≤ finrank K (evalAt D r).range := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  by_contra! no
  have sub (F : D) (r : V K) (rn : F.val r ≠ 0) (G : D) :
      G.val r ∈ Submodule.span K {F.val r} := by
    have h := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show F.val r ∈ (evalAt D r).range from ⟨F,rfl⟩))
      ((Nat.le_of_lt_succ (no r)).trans_eq (finrank_span_singleton rn).symm)
    exact h.ge ⟨G,rfl⟩
  have line (F : D) (v : V K) (vn : F.val v ≠ 0) (G : D) (r : V K) (zero : F.val r = 0) :
      G.val r ∈ Submodule.span K {F.val v} := by
    have h := sub F (v+r) (by rw [map_add,zero,add_zero];exact vn) G
    rw [map_add,map_add,zero,add_zero] at h
    exact (Submodule.add_mem_iff_right _ (sub F v vn G)).mp h
  obtain ⟨u,un⟩ := exists_ne (0 : V K)
  have nonzero : (evalAt D u).ker ≠ ⊥ := by
    intro h
    have e := (evalAt D u).finrank_range_add_finrank_ker
    rw [h,finrank_bot] at e
    exact (show ∀ a b : ℕ, a+0=b → a<2 → 2≤b → False by omega) _ _ e (no u) two
  obtain ⟨F,hu,fn⟩ := (Submodule.ne_bot_iff _).mp nonzero
  have wide (r : V K) (rn : r ≠ 0) : ∃ G : D, G.val r ≠ 0 := by
    obtain ⟨_,⟨G,rfl⟩,nz⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp (pos r rn))
    exact ⟨G,nz⟩
  obtain ⟨A,an⟩ := wide u un
  obtain ⟨v,vn⟩ := DFunLike.ne_iff.mp (show F.val ≠ 0 from fun e => fn (Subtype.ext e))
  have nz : F.val v ≠ 0 := vn
  let L := Submodule.span K {A.val u}
  have dl : finrank K L = 1 := finrank_span_singleton an
  have same (r : V K) (fr : F.val r ≠ 0) : Submodule.span K {F.val r} = L :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (line F r fr A u hu)) (by rw [finrank_span_singleton fr,finrank_span_singleton an])).symm
  have into (G : D) (r : V K) : G.val r ∈ L := by
    by_cases e : F.val r = 0
    · exact (same v nz).le (line F v nz G r e)
    exact (same r e).le (sub F r e G)
  let T : V K →ₗ[K] D →ₗ[K] L :=
    { toFun := fun r => (evalAt D r).codRestrict L (fun G => into G r)
      map_add' := by
        intro p q
        apply LinearMap.ext
        intro G
        exact Subtype.ext (map_add G.val p q)
      map_smul' := by
        intro c p
        apply LinearMap.ext
        intro G
        exact Subtype.ext (map_smul G.val c p) }
  have ti : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r h
    by_contra rn
    obtain ⟨G,gn⟩ := wide r rn
    exact gn (congrArg Subtype.val (DFunLike.congr_fun h G))
  have bound := LinearMap.finrank_le_finrank_of_injective ti
  rw [Module.finrank_linearMap,dl,mul_one,show finrank K (V K) = 4 by simp [V]] at bound
  omega

end
end Length39.Four
