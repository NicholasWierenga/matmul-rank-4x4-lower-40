module

public import QuotientRatio

@[expose] public section

/-! A three-space of operators from dimension four having evaluation
rank at least two everywhere off zero has a row of injective evaluation.
The argument is by variation of a pencil and the square pencil lemma. -/
namespace DefectRatio
open Module
noncomputable section

variable {K X S : Type*} [Field K] [Infinite K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup S] [Module K S]

theorem perturb_injection (A B : X →ₗ[K] S) (inj : Function.Injective A) :
    ∃ c : K, Function.Injective (B - c • A) := by
  let T : End K X := A.leftInverse.comp B
  obtain ⟨c,hc⟩ := T.finite_hasEigenvalue.exists_notMem
  refine ⟨c,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro x hx
  by_contra xn
  apply hc
  apply End.hasEigenvalue_iff.mpr
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨x,End.mem_eigenspace_iff.mpr ?_,xn⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero] at hx
  change A.leftInverse (B x) = _
  rw [hx,map_smul,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]

theorem image_variation (A B : X →ₗ[K] S) (cap : finrank K A.ker ≤ 1)
    (x : X) (ax : A x = 0) (bad : ∀ c : K, ¬Function.Injective (B - c • A)) :
    B x ∈ A.range := by
  by_contra out
  have nz : B x ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
  have xn : x ≠ 0 := fun e => nz (by rw [e,map_zero])
  have line : A.ker ≤ Submodule.span K {x} :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show x ∈ A.ker from ax)) (by rw [finrank_span_singleton xn];exact cap)).ge
  obtain ⟨ell,heval⟩ := norm_dual (K:=K) xn
  let U := Submodule.span K {B x}
  let L := (U.mkQ.comp A).prod ell
  let N := (U.mkQ.comp B).prod (0 : Dual K X)
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have m : A y ∈ U := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hy)
    have z : ell y = 0 := congrArg Prod.snd hy
    obtain ⟨t,h⟩ := Submodule.mem_span_singleton.mp m
    have k : y ∈ A.ker := by
      by_cases tn : t = 0
      · rw [LinearMap.mem_ker,← h,tn,zero_smul]
      exact (out ((Submodule.smul_mem_iff _ tn).mp (h.symm ▸ (show A y ∈ A.range from ⟨_,rfl⟩)))).elim
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (line k)
    rw [map_smul,heval,smul_eq_mul,mul_one] at z
    rw [z,zero_smul]
  obtain ⟨c,hc⟩ := perturb_injection L N inj
  apply bad c
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y e
  have zero : (B-c • A) x = B x := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,ax,smul_zero,sub_zero]
  have proj : (N-c • L) (y-ell y • x) = 0 := by
    apply Prod.ext
    · change U.mkQ (B (y-ell y • x)) - c • U.mkQ (A (y-ell y • x)) = 0
      rw [← map_smul,← map_sub]
      change U.mkQ ((B-c • A) (y-ell y • x)) = 0
      rw [map_sub,e,map_smul,zero]
      have ux : U.mkQ (B x) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr
        (Submodule.subset_span (Set.mem_singleton _))
      rw [map_sub,map_zero,map_smul,ux,smul_zero,sub_zero]
    · change (0 : K) - c • ell (y-ell y • x) = 0
      simp only [map_sub,map_smul,heval,smul_eq_mul,mul_one,sub_self,mul_zero]
  have eq := sub_eq_zero.mp (hc (proj.trans (map_zero _).symm))
  rw [eq,map_smul,zero] at e
  exact eq.trans (by rw [(smul_eq_zero.mp e).resolve_right nz,zero_smul])

variable {D : Submodule K ((Fin 4 → K) →ₗ[K] S)}
variable [FiniteDimensional K D]
variable (dim : finrank K D = 3)
variable (cap : ∀ u, u ≠ 0 → finrank K (rowRead D u).ker ≤ 1)
variable (bad : ∀ u, ¬ Function.Injective (rowRead D u))

include cap bad in
theorem inclusion {u : Fin 4 → K} (un : u ≠ 0)
    (d : D) (kill : d.val u = 0) : d.val.range ≤ (rowRead D u).range := by
  rintro _ ⟨v,rfl⟩
  apply image_variation _ (rowRead D v) (cap u un) d kill
  intro c
  have h := bad (v-c • u)
  rwa [map_sub,map_smul] at h

variable [IsAlgClosed K]

include dim cap bad in
theorem only_line (d : D) (dn : d ≠ 0) (u : Fin 4 → K) (un : u ≠ 0)
    (kill : d.val u = 0) : finrank K d.val.range ≤ 1 := by
  by_contra! many
  have shared (v : Fin 4 → K) (vn : v ≠ 0) (hv : d.val v = 0) :
      d.val.range = (rowRead D v).range ∧ finrank K (rowRead D v).range = 2 := by
    have h := (rowRead D v).finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show d ∈ (rowRead D v).ker from hv))
    rw [finrank_span_singleton dn] at l
    have e := cap v vn
    exact ⟨Submodule.eq_of_le_of_finrank_le (inclusion cap bad vn d hv) (by omega),by omega⟩
  have rk : finrank K d.val.range = 2 := by
    rw [(shared u un kill).1];exact (shared u un kill).2
  let L := Submodule.span K {d}
  obtain ⟨Y,hY⟩ := L.exists_isCompl
  have yd : finrank K Y = 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq L Y
    rw [hY.sup_eq_top,hY.inf_eq_bot,finrank_top,finrank_bot,show finrank K L = 1 from
      finrank_span_singleton dn] at e
    omega
  have inRange (x : Y) (v : d.val.ker) : rowRead D v.val x.val ∈ d.val.range := by
    by_cases vn : v.val = 0
    · rw [vn,map_zero,LinearMap.zero_apply];exact Submodule.zero_mem _
    rw [(shared _ vn v.property).1]
    exact ⟨_,rfl⟩
  let F : Y →ₗ[K] d.val.ker →ₗ[K] d.val.range :=
    { toFun := fun x => (((rowRead D).flip x.val).domRestrict d.val.ker).codRestrict _ (inRange x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        exact Subtype.ext (map_add (rowRead D v.val) x.val y.val)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        exact Subtype.ext (map_smul (rowRead D v.val) c x.val) }
  have nz (x : Y) (v : d.val.ker) (e : F x v = 0) : x = 0 ∨ v = 0 := by
    by_cases vn : v.val = 0
    · exact Or.inr (Subtype.ext vn)
    have eq : L = (rowRead D v.val).ker := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show d ∈ (rowRead D v.val).ker from v.property))
      (by unfold L;rw [finrank_span_singleton dn];exact cap _ vn)
    have h : x.val ∈ (rowRead D v.val).ker := LinearMap.mem_ker.mpr (congrArg Subtype.val e)
    exact Or.inl (Subtype.ext (Submodule.disjoint_def.mp hY.disjoint _ (eq.ge h) x.property))
  let _ : Nontrivial Y := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K Y)
  have le := MMRank.finrank_right_le_one_of_nonsingular_bilinear (K:=K) (T:=↥Y) (U:=↥d.val.ker) (V:=↥d.val.range) (yd.trans rk.symm) F nz
  have h := d.val.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

include dim cap in
theorem injective_row : ∃ u, Function.Injective (rowRead D u) := by
  by_contra! none
  have get (u : Fin 4 → K) (un : u ≠ 0) :
      ∃ d : D, d ≠ 0 ∧ d.val u = 0 ∧ 3 ≤ finrank K d.val.ker := by
    have h : (rowRead D u).ker ≠ ⊥ := fun e => none u (LinearMap.ker_eq_bot.mp e)
    obtain ⟨d,hd,dn⟩ := (Submodule.ne_bot_iff _).mp h
    have size := only_line dim cap none d dn u un hd
    have k := d.val.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at k
    exact ⟨d,dn,hd,by omega⟩
  obtain ⟨u,un⟩ := exists_ne (0 : Fin 4 → K)
  obtain ⟨d,dn,_,dd⟩ := get u un
  obtain ⟨v,vn⟩ := DFunLike.ne_iff.mp (show d.val ≠ 0 from fun h => dn (Subtype.ext h))
  have dv : d.val v ≠ 0 := vn
  obtain ⟨e,en,ev,de⟩ := get v (fun h => dv (by rw [h,map_zero]))
  have both := Submodule.finrank_sup_add_finrank_inf_eq d.val.ker e.val.ker
  have hi := (d.val.ker ⊔ e.val.ker : Submodule K (Fin 4 → K)).finrank_le
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at hi
  let H := (d.val.ker ⊓ e.val.ker : Submodule K (Fin 4 → K))
  have pos : 1 ≤ finrank K H := by unfold H;omega
  obtain ⟨w,hw,wn⟩ := H.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show e ∈ (rowRead D w).ker from hw.2))
    (by rw [finrank_span_singleton en];exact cap _ wn)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (line.ge (show d ∈ (rowRead D w).ker from hw.1))
  apply dv
  rw [← ht,Submodule.coe_smul,LinearMap.smul_apply,ev,smul_zero]

end
end DefectRatio
#print axioms DefectRatio.injective_row
