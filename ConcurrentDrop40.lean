module

public import CommonEigen
public import RankOpen
public import MMRank.RestrictedRankBudget

@[expose] public section

/-! Two homogeneous determinant curves in a projective plane meet.
Normalize at a common nonsingular member and use the square pencil
on the space of intertwiners. This avoids intersection theory. -/
namespace Length39.Four
open MMRank Module
noncomputable section

variable {K U X Y H : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]

theorem some_singular [Nontrivial X] (F : H →ₗ[K] X →ₗ[K] Y)
    (many : 2 ≤ finrank K H) (square : finrank K Y ≤ finrank K X) :
    ∃ h, h ≠ 0 ∧ ∃ x, x ≠ 0 ∧ F h x = 0 := by
  by_contra! no
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos (show 0 < finrank K H by omega)
  obtain ⟨u,un⟩ := exists_ne (0 : H)
  have inj : Function.Injective (F u) := (injective_iff_map_eq_zero _).mpr
    (fun x hx => by_contra (fun xn => no u un x xn hx))
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) square
  have non (x : X) (h : H) (z : F.flip x h = 0) : x = 0 ∨ h = 0 :=
    by_contra fun e => no h (not_or.mp e).2 x (not_or.mp e).1 z
  have one := finrank_right_le_one_of_nonsingular_bilinear eq F.flip non
  omega

omit [IsAlgClosed K] [FiniteDimensional K Y] in
theorem inj_from_rank (F G : X →ₗ[K] Y) (fi : Function.Injective F)
    (h : finrank K F.range ≤ finrank K G.range) : Function.Injective G := by
  rw [LinearMap.finrank_range_of_inj fi] at h
  have := G.finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

omit [FiniteDimensional K H] in
theorem common_anchor [Nontrivial U] (A : H →ₗ[K] Module.End K U)
    (B : H →ₗ[K] X →ₗ[K] Y)
    (a b : H) (ha : Function.Injective (A a)) (hb : Function.Injective (B b)) :
    ∃ c, c ≠ 0 ∧ Function.Injective (A c) ∧ Function.Injective (B c) := by
  obtain ⟨t,ht⟩ := (((Rank38.finite_drop (A a) (A b)).union
    ((Rank38.finite_drop (B b) (B a)).image (fun c : K => c⁻¹))).insert 0).exists_notMem
  have nz : t ≠ 0 := fun e => ht (Or.inl e)
  have inj : Function.Injective (A (b - t • a)) := by
    rw [map_sub,map_smul]
    exact inj_from_rank _ _ ha (le_of_not_gt fun e => ht (Or.inr (Or.inl e)))
  have nn : b - t • a ≠ 0 := by
    intro h
    obtain ⟨u,un⟩ := exists_ne (0 : U)
    exact un (inj (by rw [h,map_zero];rfl))
  have other : Function.Injective (B (a - t⁻¹ • b)) := by
    rw [map_sub,map_smul]
    exact inj_from_rank _ _ hb (le_of_not_gt fun e => ht (Or.inr (Or.inr ⟨t⁻¹,e,inv_inv t⟩)))
  refine ⟨_,nn,inj,?_⟩
  have e : b - t • a = (-t) • (a - t⁻¹ • b) := by
    rw [neg_smul,smul_sub,smul_inv_smul₀ nz,neg_sub]
  rw [e,map_smul]
  exact fun x y h => other (smul_right_injective (M:=Y) (neg_ne_zero.mpr nz) h)

theorem common_eigen (A : Module.End K U) (B : Module.End K X)
    (T : X →ₗ[K] U) (tn : T ≠ 0) (eq : A.comp T = T.comp B) :
    ∃ c : K, (∃ u, u ≠ 0 ∧ A u = c • u) ∧ (∃ x, x ≠ 0 ∧ B x = c • x) := by
  let R := T.range
  have stable : ∀ x : U, x ∈ R → A x ∈ R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨B x,(DFunLike.congr_fun eq x).symm⟩
  let P : Module.End K R := A.restrict stable
  have rn : R ≠ ⊥ := fun h => tn (LinearMap.range_eq_bot.mp h)
  let _ : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr rn
  obtain ⟨c,hc⟩ := P.exists_eigenvalue
  obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
  have ue := Module.End.mem_eigenspace_iff.mp hu.1
  refine ⟨c,⟨u.val,fun h => hu.2 (Subtype.ext h),congrArg Subtype.val ue⟩,?_⟩
  by_contra! none
  let F := B - c • LinearMap.id
  let G := P - c • LinearMap.id
  have fi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact by_contra fun xn => none x xn (sub_eq_zero.mp h)
  have gs : Function.Surjective G := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp fi x
    refine ⟨⟨T y,y,rfl⟩,Subtype.ext ?_⟩
    change A (T y) - c • T y = T x
    rw [← hy]
    change A (T y) - c • T y = T (B y - c • y)
    rw [map_sub,map_smul,show A (T y) = T (B y) from DFunLike.congr_fun eq y]
  exact hu.2 (LinearMap.injective_iff_surjective.mpr gs
    ((show G u = 0 from sub_eq_zero.mpr ue).trans (map_zero G).symm))

theorem simultaneous_drop [Nontrivial U] [Nontrivial X] (A : H →ₗ[K] Module.End K U)
    (B : H →ₗ[K] X →ₗ[K] Y) (three : 3 ≤ finrank K H) (square : finrank K Y ≤ finrank K X) :
    ∃ h, h ≠ 0 ∧ (∃ u, u ≠ 0 ∧ A h u = 0) ∧ (∃ x, x ≠ 0 ∧ B h x = 0) := by
  by_cases first : ∃ a, Function.Injective (A a)
  case neg =>
    obtain ⟨h,hn,x,xn,z⟩ := some_singular B (by omega) square
    have ne : (A h).ker ≠ ⊥ := fun e => first ⟨h,LinearMap.ker_eq_bot.mp e⟩
    obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp ne
    exact ⟨h,hn,⟨u,un,hu⟩,x,xn,z⟩
  by_cases second : ∃ b, Function.Injective (B b)
  case neg =>
    obtain ⟨h,hn,u,un,z⟩ := some_singular A (by omega) le_rfl
    have ne : (B h).ker ≠ ⊥ := fun e => second ⟨h,LinearMap.ker_eq_bot.mp e⟩
    obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp ne
    exact ⟨h,hn,⟨u,un,z⟩,x,xn,hx⟩
  obtain ⟨a,ha⟩ := first
  obtain ⟨b,hb⟩ := second
  obtain ⟨v,vn,va,vb⟩ := common_anchor A B a b ha hb
  let E := LinearEquiv.ofInjectiveOfFinrankEq (A v) va rfl
  let F := LinearEquiv.ofInjectiveOfFinrankEq (B v) vb
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective vb) square)
  let L := Submodule.span K {v}
  obtain ⟨W,cw⟩ := L.exists_isCompl
  have dw : 2 ≤ finrank K W := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [cw.sup_eq_top,cw.inf_eq_bot,finrank_top,finrank_bot,
      show finrank K L = 1 from finrank_span_singleton vn] at e
    omega
  let A' := fun w : W => E.symm.toLinearMap.comp (A w.val)
  let B' := fun w : W => F.symm.toLinearMap.comp (B w.val)
  let N : W →ₗ[K] Module.End K (X →ₗ[K] U) :=
    { toFun := fun w =>
        { toFun := fun T => (A' w).comp T - T.comp (B' w)
          map_add' := by intros; rw [LinearMap.comp_add,LinearMap.add_comp];abel
          map_smul' := by intros; rw [LinearMap.comp_smul,LinearMap.smul_comp,smul_sub];rfl }
      map_add' := by
        intro p q
        apply LinearMap.ext
        intro T
        apply LinearMap.ext
        intro x
        change E.symm (A (p.val + q.val) (T x)) - T (F.symm (B (p.val + q.val) x)) =
          E.symm (A p.val (T x)) - T (F.symm (B p.val x)) +
          (E.symm (A q.val (T x)) - T (F.symm (B q.val x)))
        simp only [map_add,LinearMap.add_apply]
        abel
      map_smul' := by
        intro c p
        apply LinearMap.ext
        intro T
        apply LinearMap.ext
        intro x
        change E.symm (A (c • p.val) (T x)) - T (F.symm (B (c • p.val) x)) =
          c • (E.symm (A p.val (T x)) - T (F.symm (B p.val x)))
        simp only [map_smul,LinearMap.smul_apply,smul_sub] }
  let _ : Nontrivial (X →ₗ[K] U) := Module.nontrivial_of_finrank_pos (R:=K)
    (by rw [Module.finrank_linearMap]; exact Nat.mul_pos finrank_pos finrank_pos)
  obtain ⟨w,wn,T,tn,e⟩ := some_singular N dw le_rfl
  obtain ⟨c,⟨u,un,hu⟩,x,xn,hx⟩ := common_eigen (A' w) (B' w) T tn (sub_eq_zero.mp e)
  have nz : w.val - c • v ≠ 0 := by
    intro h
    apply wn
    exact Subtype.ext (Submodule.disjoint_def.mp cw.disjoint w.val
      (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩) w.property)
  refine ⟨_,nz,⟨u,un,?_⟩,x,xn,?_⟩
  · change E.symm (A w.val u) = c • u at hu
    have eq := congrArg E hu
    rw [E.apply_symm_apply,map_smul] at eq
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
    exact sub_eq_zero.mpr eq
  change F.symm (B w.val x) = c • x at hx
  have eq := congrArg F hx
  rw [F.apply_symm_apply,map_smul] at eq
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  exact sub_eq_zero.mpr eq

end
end Length39.Four

#print axioms Length39.Four.simultaneous_drop
