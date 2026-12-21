module

public import PlaneColumns40

@[expose] public section

/-! Symmetrizing column maps on a space with broad row evaluations. -/
namespace Length39.Small.Plane
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}
variable {J : Chart K} {R : Test K} {C : Submodule K (M4 K)}
variable {D E : ColMap K}

variable {H : Submodule K (Chart K)}

theorem killed (d : D ∈ SixLimit.sym H) {u : P3 K} (du : D u = 0) :
    D.range ≤ coordinateOrthogonal ((Rank38.rowEval u).domRestrict H).range := by
  rintro _ ⟨v,rfl⟩ _ ⟨X,rfl⟩
  change (u ᵥ* X.val) ⬝ᵥ D v = 0
  rw [d _ X.property,du,dotProduct_zero]

theorem unique_eval (d : D ∈ SixLimit.sym H) {u : P3 K} (du : D u = 0)
    (full : Function.Surjective ((Rank38.rowEval u).domRestrict H)) : D = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  have h := killed d du (show D v ∈ D.range from ⟨v,rfl⟩) (Pi.single i 1)
    (LinearMap.range_eq_top.mpr full |>.ge trivial)
  simpa using h

theorem singular_dim (hi : ∀ u : P3 K, u ≠ 0 →
    3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (d : D ∈ SixLimit.sym H) (bad : ¬Function.Injective D) :
    2 ≤ finrank K D.ker := by
  obtain ⟨u,hu,un⟩ := D.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
  have h := Submodule.finrank_mono (killed d (LinearMap.mem_ker.mp hu))
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at h
  have eq := D.finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at eq
  have low : finrank K D.range ≤ 1 := h.trans (Nat.sub_le_sub_left (hi u un) 4)
  omega

theorem one_injective (hi : ∀ u : P3 K, u ≠ 0 →
    3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (full : ∃ u : P3 K, Function.Surjective ((Rank38.rowEval u).domRestrict H))
    (d : D ∈ SixLimit.sym H) (e : E ∈ SixLimit.sym H)
    (dn : D ≠ 0) (en : E ∉ Submodule.span K {D}) :
    Function.Injective D ∨ Function.Injective E := by
  by_contra! h
  have ld := singular_dim hi d h.1
  have le := singular_dim hi e h.2
  have eq := Submodule.finrank_sup_add_finrank_inf_eq D.ker E.ker
  have size : finrank K ↥(D.ker ⊔ E.ker : Submodule K (P3 K)) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq (by simp [P3])
  obtain ⟨v,hv,vn⟩ := (D.ker ⊓ E.ker : Submodule K (P3 K)).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨w,hw⟩ := full
  have nw : D w ≠ 0 := by intro z;exact dn (unique_eval d z hw)
  let L := coordinateOrthogonal ((Rank38.rowEval v).domRestrict H).range
  have top : Submodule.span K {D w} = L := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (killed d (LinearMap.mem_ker.mp hv.1) ⟨w,rfl⟩)) ?_
    unfold L
    rw [finrank_span_singleton nw,finrank_coordinateOrthogonal,Fintype.card_fin]
    exact Nat.sub_le_sub_left (hi v vn) 4
  have hit : E w ∈ L := killed e (LinearMap.mem_ker.mp hv.2) ⟨w,rfl⟩
  rw [← top] at hit
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hit
  exact en (Submodule.mem_span_singleton.mpr ⟨c,sub_eq_zero.mp
    (unique_eval ((SixLimit.sym H).sub_mem ((SixLimit.sym H).smul_mem c d) e)
      (by rw [LinearMap.sub_apply,LinearMap.smul_apply,hc,sub_self]) hw)⟩)

theorem injective_top [IsAlgClosed K] (hi : ∀ u : P3 K, u ≠ 0 →
    3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (d : D ∈ SixLimit.sym H) (e : E ∈ SixLimit.sym H)
    (inj : Function.Injective D) (en : E ∉ Submodule.span K {D}) :
    D.range ⊔ E.range = ⊤ := by
  by_contra bad
  have sub : E.range ≤ D.range := by
    have less := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
    rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at less
    have proj : finrank K D.range = 3 :=
      (LinearMap.finrank_range_of_inj inj).trans (by simp [P3])
    exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)).symm
  let T : Module.End K (P3 K) := (LinearEquiv.ofInjective D inj).symm.toLinearMap.comp
    (E.codRestrict D.range fun x => sub ⟨x,rfl⟩)
  have val (x : P3 K) : D (T x) = E x := LinearEquiv.ofInjective_symm_apply D (h:=inj) _
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  let F := E - c • D
  have sym : F ∈ SixLimit.sym H := (SixLimit.sym H).sub_mem e ((SixLimit.sym H).smul_mem c d)
  have notinj : ¬ Function.Injective F := by
    intro yes
    apply hx.2
    apply yes
    rw [map_zero,show F = E - c • D by rfl,LinearMap.sub_apply,LinearMap.smul_apply,
      ← val,hx.apply_eq_smul,map_smul,sub_self]
  have ex : ∃ v, F v ≠ 0 := by
    by_contra! h
    exact en (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp
      (show E - c • D = 0 from LinearMap.ext h)).symm⟩)

  obtain ⟨v,hv⟩ := ex
  have mem : F v ∈ D.range := D.range.sub_mem (sub ⟨v,rfl⟩)
    (D.range.smul_mem c ⟨v,rfl⟩)
  obtain ⟨u,hu⟩ := mem
  have un : u ≠ 0 := fun z => hv (hu.symm.trans (by rw [z,map_zero]))
  have land : F.ker.map D ≤ coordinateOrthogonal ((Rank38.rowEval u).domRestrict H).range := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨X,rfl⟩
    change (u ᵥ* X.val) ⬝ᵥ D y = 0
    rw [d _ X.property,hu,sym _ X.property,LinearMap.mem_ker.mp hy,dotProduct_zero]
  have lim := Submodule.finrank_mono land
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at lim
  have bound : finrank K F.ker ≤ 1 :=
    (Submodule.equivMapOfInjective D inj F.ker).finrank_eq.le.trans
      (lim.trans (Nat.sub_le_sub_left (hi u un) 4))
  exact (show ¬ 2 ≤ 1 by decide) ((singular_dim hi sym notinj).trans bound)

theorem pair_top [IsAlgClosed K] (hi : ∀ u : P3 K, u ≠ 0 →
    3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (full : ∃ u : P3 K, Function.Surjective ((Rank38.rowEval u).domRestrict H))
    (d : D ∈ SixLimit.sym H) (e : E ∈ SixLimit.sym H)
    (dn : D ≠ 0) (en : E ∉ Submodule.span K {D}) :
    D.range ⊔ E.range = ⊤ := by
  rcases one_injective hi full d e dn en with inj | inj
  · exact injective_top hi d e inj en
  rw [sup_comm]
  apply injective_top hi e d inj
  intro bad
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp bad
  have cn : c ≠ 0 := fun z => dn (hc.symm.trans (by rw [z,zero_smul]))
  apply en
  apply (Submodule.smul_mem_iff _ cn).mp
  rw [hc]
  exact Submodule.mem_span_singleton_self _

theorem choose_pair (W : Submodule K (ColMap K)) (big : 2 ≤ finrank K W) :
    ∃ D ∈ W, ∃ E ∈ W, D ≠ 0 ∧ E ∉ Submodule.span K {D} := by
  obtain ⟨D,d,dn⟩ := W.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have out : ¬W ≤ Submodule.span K {D} := by
    intro le
    have bad := big.trans (Submodule.finrank_mono le)
    rw [finrank_span_singleton dn] at bad
    contradiction
  obtain ⟨E,e,en⟩ := Set.not_subset.mp out
  exact ⟨D,d,E,e,dn,en⟩

theorem ann_zero [IsAlgClosed K] (hi : ∀ u : P3 K, u ≠ 0 →
    3 ≤ finrank K ((Rank38.rowEval u).domRestrict H).range)
    (full : ∃ u : P3 K, Function.Surjective ((Rank38.rowEval u).domRestrict H))
    (big : 2 ≤ finrank K (SixLimit.sym H)) :
    ∀ x : V K, (∀ D ∈ SixLimit.sym H, ∀ u, x ⬝ᵥ D u = 0) → x = 0 := by
  intro x hx
  obtain ⟨D,d,E,e,dn,en⟩ := choose_pair _ big
  have tot := pair_top hi full d e dn en
  funext i
  have m : Pi.single i 1 ∈ D.range ⊔ E.range := tot.ge trivial
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp m
  have h := congrArg (fun z => x ⬝ᵥ z) eq
  rw [dotProduct_add,hx _ d,hx _ e,zero_add,dotProduct_single,mul_one] at h
  exact h.symm

end
end Length39.Small.Plane

#print axioms Length39.Small.Plane.pair_top
#print axioms Length39.Small.Plane.ann_zero

