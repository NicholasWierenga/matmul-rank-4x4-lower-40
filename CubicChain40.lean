module

public import CubicRepeated40

@[expose] public section

/-! Three copies of a three-space inside a space of dimension
at most ten. Compare the first two coordinate pairs of an
alternating family with the images of the three copies. -/
namespace Length39.Small.Pin
open Module Matrix High39
noncomputable section

variable {K M W F : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup W] [Module K W] [AddCommGroup F] [Module K F] [FiniteDimensional K F]

abbrev Triple (F : Type*) := F × F × F

structure Chain (K M W F : Type*) [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup W] [Module K W] [AddCommGroup F] [Module K F] where
  dim : finrank K F = 3
  A : Submodule K M
  cap : finrank K A ≤ 10
  L : F →ₗ[K] W
  R : F →ₗ[K] W
  sep : ∀ x y, L x = R y → x = 0 ∧ y = 0
  c₀ : K
  c₁ : K
  c₂ : K
  read : M →ₗ[K] Triple W
  pack : Triple F →ₗ[K] M
  mem : ∀ w, pack w ∈ A
  test : ∀ x y z, read (pack (x,y,z)) =
    (L x - R (c₀ • z), L y - R (x + c₁ • z), L z - R (y + c₂ • z))

namespace Chain
variable (C : Chain K M W F)
include C

omit [FiniteDimensional K M] [FiniteDimensional K F] in
theorem detect : Function.Injective (C.read.comp C.pack) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y,z⟩ e
  rw [LinearMap.comp_apply,C.test] at e
  obtain ⟨h,k⟩ := Prod.mk.inj (show _ = ((0:W),(0:W),(0:W)) from e)
  obtain ⟨j,l⟩ := Prod.mk.inj k
  exact Prod.ext (C.sep _ _ (sub_eq_zero.mp h)).1
    (Prod.ext (C.sep _ _ (sub_eq_zero.mp j)).1 (C.sep _ _ (sub_eq_zero.mp l)).1)

omit [FiniteDimensional K M] [FiniteDimensional K F] in
theorem vanish {u v w : W}
    (a : (v,-u,0) ∈ (C.read.comp C.pack).range)
    (b : (w,0,-u) ∈ (C.read.comp C.pack).range) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨⟨x,y,z⟩,h⟩ := a
  obtain ⟨⟨p,q,r⟩,e⟩ := b
  rw [LinearMap.comp_apply,C.test] at h e
  simp only [Prod.mk.injEq] at h e
  obtain ⟨h₀,h₁,h₂⟩ := h
  obtain ⟨e₀,e₁,e₂⟩ := e
  obtain ⟨rfl,h'⟩ := C.sep _ _ (sub_eq_zero.mp h₂)
  rw [smul_zero,add_zero] at h'
  subst y
  simp only [smul_zero,add_zero,map_zero,sub_zero,zero_sub,neg_inj] at h₀ h₁
  have hr : r = 0 := (C.sep r (q+C.c₂ • r-x) (by
    rw [map_sub,h₁]
    exact sub_eq_iff_eq_add.mp e₂ |>.trans (by rw [add_comm,sub_eq_add_neg]))).1
  subst r
  rw [smul_zero,add_zero] at e₁
  obtain ⟨rfl,rfl⟩ := C.sep _ _ (sub_eq_zero.mp e₁)
  simp only [smul_zero,zero_add,add_zero,map_zero,sub_zero,eq_neg_iff_add_eq_zero] at e₀ e₂
  have xu : x = 0 := (C.sep 0 x (by rw [map_zero,h₁,e₂])).2
  subst x
  exact ⟨e₂,h₀.symm.trans (map_zero _),e₀.symm⟩

theorem small : finrank K (C.A.map C.pack.range.mkQ) ≤ 1 := by
  have le : C.pack.range ≤ C.A := by rintro _ ⟨w,rfl⟩;exact C.mem w
  have h := count_kernel C.pack.range.mkQ C.A
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le,LinearMap.finrank_range_of_inj
    (Function.Injective.of_comp C.detect),Module.finrank_prod,Module.finrank_prod,C.dim] at h
  have cap := C.cap
  omega

theorem choose (P Q : F →ₗ[K] M) (pm : ∀ h, P h ∈ C.A) (qm : ∀ h, Q h ∈ C.A) :
    ∃ h : F, h ≠ 0 ∧ P h ∈ C.pack.range ∧ Q h ∈ C.pack.range := by
  let q := C.pack.range.mkQ
  let B := C.A.map q
  let V := (q.comp P).codRestrict B (fun h => ⟨_,pm h,rfl⟩)
  let W := (q.comp Q).codRestrict B (fun h => ⟨_,qm h,rfl⟩)
  have small : finrank K (B × B) < finrank K F := by
    rw [Module.finrank_prod,C.dim]
    have h : finrank K B ≤ 1 := C.small
    omega
  obtain ⟨h,hh,hn⟩ := (V.prod W).ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt small)
  have vh : V h = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hh)
  have wh : W h = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hh)
  exact ⟨h,hn,(Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val vh),
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val wh)⟩

theorem full (bad : ¬∀ w ∈ C.A, C.read w = 0 → w = 0) :
    C.A.map C.read ≤ (C.read.comp C.pack).range := by
  push Not at bad
  obtain ⟨w,hw,hz,wn⟩ := bad
  have pos := Submodule.one_le_finrank_iff.mpr <| (C.A ⊓ C.read.ker).ne_bot_iff.mpr
    ⟨w,⟨hw,hz⟩,wn⟩
  have le : (C.read.comp C.pack).range ≤ C.A.map C.read := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,C.mem x,rfl⟩
  apply (Submodule.eq_of_le_of_finrank_le le ?_).ge
  rw [LinearMap.finrank_range_of_inj C.detect,Module.finrank_prod,Module.finrank_prod,C.dim]
  have d := count_kernel C.read C.A
  have cap := C.cap
  omega

theorem solve (P Q T R : F →ₗ[K] M) (U V W : F → W)
    (pm : ∀ h, P h ∈ C.A) (qm : ∀ h, Q h ∈ C.A)
    (tm : ∀ h, T h ∈ C.A) (rm : ∀ h, R h ∈ C.A)
    (pv : ∀ h, C.read (P h) = (V h,-U h,0))
    (qv : ∀ h, C.read (Q h) = (W h,0,-U h))
    (tv : ∀ h, C.read (T h) = (0,W h,-V h)) :
    ∃ h, h ≠ 0 ∧ U h = 0 ∧ V h = 0 ∧ W h = 0 ∧
      (P h = 0 ∧ Q h = 0 ∧ T h = 0 ∨ R h ∈ C.pack.range) := by
  by_cases good : ∀ w ∈ C.A, C.read w = 0 → w = 0
  · obtain ⟨h,hn,⟨y,hy⟩,z,hz⟩ := C.choose P Q pm qm
    obtain ⟨u,v,w⟩ := C.vanish (u:=U h) (v:=V h) (w:=W h)
      ⟨y,(congrArg C.read hy).trans (pv h)⟩ ⟨z,(congrArg C.read hz).trans (qv h)⟩
    refine ⟨h,hn,u,v,w,Or.inl ⟨good _ (pm h) ?_,good _ (qm h) ?_,good _ (tm h) ?_⟩⟩
    · rw [pv,u,v,neg_zero];rfl
    · rw [qv,u,w,neg_zero];rfl
    rw [tv,v,w,neg_zero];rfl
  obtain ⟨h,hn,hr,_⟩ := C.choose R R rm rm
  obtain ⟨u,v,w⟩ := C.vanish (u:=U h) (v:=V h) (w:=W h)
    (C.full good ⟨_,pm h,pv h⟩) (C.full good ⟨_,qm h,qv h⟩)
  exact ⟨h,hn,u,v,w,Or.inr hr⟩

end Chain

end
end Length39.Small.Pin
#print axioms Length39.Small.Pin.Chain.solve
