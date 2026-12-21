module

public import PlaneOutputs40

@[expose] public section

/-! Families of rank-one maps in the image of a conductor defect. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
variable {f g h p x y : V K} {U : Submodule K (V K)}
  {R : Submodule K (V K →ₗ[K] Y)}


def simple (K Y : Type*) [Field K] [AddCommGroup Y] [Module K Y] :
    V K →ₗ[K] Y →ₗ[K] V K →ₗ[K] Y :=
  (LinearMap.smulRightₗ).comp (dotProductBilin K K)

abbrev targets (R : Submodule K (V K →ₗ[K] Y)) (f : V K) := R.comap (simple K Y f)
abbrev simpleMaps (R : Submodule K (V K →ₗ[K] Y)) (f : V K) :=
  (targets R f).map (simple K Y f)

omit [FiniteDimensional K Y] in
theorem simple_apply (f : V K) (w : Y) (v : V K) :
    simple K Y f w v = (f ⬝ᵥ v) • w := rfl

omit [FiniteDimensional K Y] in
theorem simple_inj (fn : f ≠ 0) : Function.Injective (simple K Y f) := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  intro b c eq
  have h := DFunLike.congr_fun eq v
  rwa [simple_apply,simple_apply,dotProduct_comm,hv,one_smul,one_smul] at h

omit [FiniteDimensional K Y] in
theorem simple_total : simpleMaps R f ≤ R :=
  Submodule.map_comap_le _ _

omit [FiniteDimensional K Y] in
theorem simple_dim (R : Submodule K (V K →ₗ[K] Y)) (fn : f ≠ 0) :
    finrank K (simpleMaps R f) = finrank K (targets R f) := by
  rw [simpleMaps,← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (simple_inj fn h))

theorem simple_low (Q : X →ₗ[K] V K →ₗ[K] Y) (small : finrank K Q.ker ≤ 1)
    (fn : f ≠ 0) (big : 3 ≤ finrank K (fibre Q f)) :
    2 ≤ finrank K (targets Q.range f) := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  have e : f ⬝ᵥ v = 1 := (dotProduct_comm _ _).trans hv
  have sub : (fibre Q f).map Q ≤ simpleMaps Q.range f := by
    rintro _ ⟨z,hz,rfl⟩
    have eq : simple K Y f (Q z v) = Q z := by
      apply LinearMap.ext
      intro u
      rw [simple_apply,fibre_value Q f z hz v (e.trans_ne one_ne_zero) u,e,div_one]
    exact ⟨Q z v,(show simple K Y f (Q z v) ∈ Q.range from ⟨z,eq.symm⟩),eq⟩
  have low := Submodule.finrank_mono sub
  rw [simple_dim _ fn] at low
  have d := count_kernel Q (fibre Q f)
  have upper := Submodule.finrank_mono (show fibre Q f ⊓ Q.ker ≤ Q.ker from inf_le_right)
  omega

omit [FiniteDimensional K Y] in
theorem simple_disjoint (R : Submodule K (V K →ₗ[K] Y))
    (out : g ∉ Submodule.span K {f}) :
    Disjoint (simpleMaps R f) (simpleMaps R g) := by
  obtain ⟨v,gv,off⟩ := separate_row _ _ out
  rw [Submodule.disjoint_def]
  rintro _ ⟨w,_,rfl⟩ ⟨z,_,e⟩
  have h := DFunLike.congr_fun e v
  rw [simple_apply,simple_apply,off _ (Submodule.subset_span (Set.mem_singleton _)),zero_smul] at h
  rw [← e,(smul_eq_zero.mp h).resolve_left gv,map_zero]

omit [FiniteDimensional K Y] in
theorem combine_le (R : Submodule K (V K →ₗ[K] Y)) (fn : f ≠ 0)
    (out : g ∉ Submodule.span K {f})
    (sub : simpleMaps R (f+g) ≤ simpleMaps R f ⊔ simpleMaps R g) :
    targets R (f+g) ≤ targets R f ⊓ targets R g := by
  obtain ⟨v,gv,off⟩ := separate_row _ _ out
  intro y hy
  obtain ⟨_,⟨z,hz,rfl⟩,_,⟨w,hw,rfl⟩,e⟩ := Submodule.mem_sup.mp
    (sub (Submodule.mem_map_of_mem hy))
  rw [map_add,LinearMap.add_apply] at e
  have r := DFunLike.congr_fun e v
  rw [LinearMap.add_apply,LinearMap.add_apply,simple_apply,simple_apply,simple_apply,simple_apply,
    off _ (Submodule.subset_span (Set.mem_singleton _)),zero_smul,zero_smul,zero_add,zero_add] at r
  have eqw : w = y := by
    rw [← inv_smul_smul₀ gv w,r,inv_smul_smul₀ gv]
  subst w
  have eqz := simple_inj fn (add_right_cancel e)
  subst z
  exact ⟨hz,hw⟩

theorem combine_large (R : Submodule K (V K →ₗ[K] Y))
    (lo : ∀ f, f ≠ 0 → 2 ≤ finrank K (targets R f))
    (fn : f ≠ 0) (out : g ∉ Submodule.span K {f})
    (ne : targets R f ≠ targets R g) :
    5 ≤ finrank K ↥(simpleMaps R f ⊔ simpleMaps R g ⊔ simpleMaps R (f+g) : Submodule K _) := by
  have gn : g ≠ 0 := by rintro rfl; exact out (Submodule.zero_mem _)
  have fg : f+g ≠ 0 := by
    intro e
    exact out (Submodule.mem_span_singleton.mpr ⟨-1, by rw [neg_one_smul,eq_neg_of_add_eq_zero_right e]⟩)
  let U := simpleMaps R f ⊔ simpleMaps R g
  have size := Submodule.finrank_sup_add_finrank_inf_eq (simpleMaps R f) (simpleMaps R g)
  rw [(simple_disjoint _ out).eq_bot,finrank_bot,add_zero,simple_dim _ fn,simple_dim _ gn] at size
  have lf := lo f fn
  have lg := lo g gn
  have ls := lo _ fg
  by_contra! small
  have sub : simpleMaps R (f+g) ≤ U := by
    by_contra h
    have lt : U < U ⊔ simpleMaps R (f+g) :=
      lt_of_le_not_ge le_sup_left (fun q => h (le_sup_right.trans q))
    have d := Submodule.finrank_lt_finrank_of_lt lt
    unfold U at d
    omega
  have cap := Submodule.finrank_mono
    (show U ≤ U ⊔ simpleMaps R (f+g) from le_sup_left)
  unfold U at cap
  have l := combine_le R fn out sub
  exact ne ((Submodule.eq_of_le_of_finrank_le (l.trans inf_le_left) (by omega)).symm.trans
    (Submodule.eq_of_le_of_finrank_le (l.trans inf_le_right) (by omega)))

end
end Length39.Three
#print axioms Length39.Three.combine_large

/-! Incidence inside a three-dimensional slice. If two targets vary,
the pair spans five maps including sums and evaluation away from them
can have only two dimensions. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
variable {f g h p x y : V K} {U : Submodule K (V K)}
  {R : Submodule K (V K →ₗ[K] Y)}


abbrev cutMaps (R : Submodule K (V K →ₗ[K] Y)) (x : V K) :=
  R ⊓ (LinearMap.applyₗ x).ker

omit [FiniteDimensional K Y] in
theorem map_in (R : Submodule K (V K →ₗ[K] Y))
    (hf : f ∈ coordinateHyperplane x) : simpleMaps R f ≤ cutMaps R x := by
  apply le_inf simple_total
  rintro _ ⟨w,_,rfl⟩
  change simple K Y f w x = 0
  rw [simple_apply,dotProduct_comm,show x ⬝ᵥ f = 0 from hf,zero_smul]

omit [FiniteDimensional K Y] in
theorem targets_evaluated (R : Submodule K (V K →ₗ[K] Y))
    (hf : f ∈ coordinateHyperplane x) (nz : f ⬝ᵥ y ≠ 0) :
    targets R f ≤ (cutMaps R x).map (LinearMap.applyₗ y) := by
  intro w hw
  apply (Submodule.smul_mem_iff _ nz).mp
  exact ⟨_,map_in R hf (Submodule.mem_map_of_mem hw),rfl⟩

omit [FiniteDimensional K Y] in
theorem pair_direction (xn : x ≠ 0) (f g : V K) :
    ∃ y h : V K, h ∈ coordinateHyperplane x ∧ h ⬝ᵥ y ≠ 0 ∧
      f ⬝ᵥ y = 0 ∧ g ⬝ᵥ y = 0 := by
  let L := Submodule.span K ({f,g} : Set (V K))
  have le : finrank K L ≤ 2 := by
    classical
    have h := finrank_span_le_card (R:=K) ({f,g} : Set (V K))
    exact h.trans (by
      rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]
      by_cases e : f = g
      · subst g; simp
      rw [Set.ncard_insert_of_notMem (show f ∉ ({g} : Set (V K)) by simp [e]),Set.ncard_singleton])
  have no : ¬ coordinateHyperplane x ≤ L := by
    intro sub
    have d : finrank K (coordinateHyperplane x) ≤ finrank K L := Submodule.finrank_mono sub
    have := hyper_dim x xn
    omega
  obtain ⟨h,hm,out⟩ := Set.not_subset.mp no
  obtain ⟨y,hy,off⟩ := separate_row _ _ out
  exact ⟨y,h,hm,hy,off _ (Submodule.subset_span (by simp)),off _ (Submodule.subset_span (by simp))⟩

theorem pair_budget (R : Submodule K (V K →ₗ[K] Y)) (xn : x ≠ 0)
    (cap : finrank K (cutMaps R x) ≤ 7)
    (lo : ∀ f, f ≠ 0 → 2 ≤ finrank K (targets R f))
    (hf : f ∈ coordinateHyperplane x) (hg : g ∈ coordinateHyperplane x)
    (fn : f ≠ 0) (out : g ∉ Submodule.span K {f}) :
    finrank K (targets R f) + finrank K (targets R g) ≤ 5 ∧
    (targets R f ≠ targets R g → ∃ p h : V K, h ∈ coordinateHyperplane x ∧
      h ⬝ᵥ p ≠ 0 ∧ finrank K ((cutMaps R x).map (LinearMap.applyₗ p)) ≤ 2) := by
  obtain ⟨p,h,hm,hn,fp,gp⟩ := pair_direction xn f g
  have pos := lo h (fun e => hn (by rw [e,zero_dotProduct]))
  let W := (cutMaps R x).map (LinearMap.applyₗ p)
  have min : 2 ≤ finrank K W := pos.trans (Submodule.finrank_mono (targets_evaluated R hm hn))
  let P := simpleMaps R f ⊔ simpleMaps R g
  let U := P ⊔ simpleMaps R (f+g)
  let T := cutMaps R x ⊓ (LinearMap.applyₗ p).ker
  have step (z : V K) (hz : z ∈ coordinateHyperplane x) (eq : z ⬝ᵥ p = 0) :
      simpleMaps R z ≤ T := by
    apply le_inf (map_in R hz)
    rintro _ ⟨w,_,rfl⟩
    change simple K Y z w p = 0
    rw [simple_apply,eq,zero_smul]
  have sub : U ≤ T := sup_le (sup_le (step _ hf fp) (step _ hg gp))
    (step _ (Submodule.add_mem _ hf hg) (by rw [add_dotProduct,fp,gp,zero_add]))
  have size : finrank K W + finrank K T ≤ 7 :=
    (count_kernel (LinearMap.applyₗ p) (cutMaps R x)).le.trans cap
  have high := Submodule.finrank_mono sub
  constructor
  · have d := Submodule.finrank_sup_add_finrank_inf_eq (simpleMaps R f) (simpleMaps R g)
    have gn : g ≠ 0 := by rintro rfl;exact out (Submodule.zero_mem _)
    rw [(simple_disjoint _ out).eq_bot,finrank_bot,add_zero,simple_dim _ fn,simple_dim _ gn] at d
    have up := Submodule.finrank_mono (show P ≤ U from le_sup_left)
    change finrank K P = _ at d
    omega
  intro ne
  have b : 5 ≤ finrank K U := combine_large R lo fn out ne
  exact ⟨p,h,hm,hn,show finrank K W ≤ 2 by omega⟩

omit [FiniteDimensional K Y] in
theorem sample_pair (U : Submodule K (V K)) (dim : 2 ≤ finrank K U) :
    ∃ f ∈ U, f ≠ 0 ∧ ∃ g ∈ U, g ∉ Submodule.span K {f} := by
  obtain ⟨f,hf,fn⟩ := U.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  have out : ¬ U ≤ Submodule.span K {f} := by
    intro h
    have le := Submodule.finrank_mono h
    rw [finrank_span_singleton fn] at le
    omega
  obtain ⟨g,hg,go⟩ := Set.not_subset.mp out
  exact ⟨_,hf,fn,_,hg,go⟩

theorem slice_plane (R : Submodule K (V K →ₗ[K] Y)) (xn : x ≠ 0)
    (cap : finrank K (cutMaps R x) ≤ 7)
    (lo : ∀ f, f ≠ 0 → 2 ≤ finrank K (targets R f)) :
    ∃ W : Submodule K Y, finrank K W = 2 ∧
      ∀ f ∈ coordinateHyperplane x, W ≤ targets R f := by
  let U := coordinateHyperplane x
  have du : finrank K U = 3 := Nat.add_right_cancel (hyper_dim x xn)
  obtain ⟨f,hf,fn,g,hg,go⟩ := sample_pair U (by rw [du];decide)
  have step := pair_budget R xn cap lo hf hg fn go
  by_cases var : ∃ h ∈ U, h ∉ Submodule.span K {f} ∧ targets R f ≠ targets R h
  · obtain ⟨b,hb,bo,ne⟩ := var
    obtain ⟨p,h,hm,hp,small⟩ := (pair_budget R xn cap lo hf hb fn bo).2 ne
    let W := (cutMaps R x).map (LinearMap.applyₗ p)
    have eq (s : V K) (hs : s ∈ U) (nz : s ⬝ᵥ p ≠ 0) : targets R s = W :=
      Submodule.eq_of_le_of_finrank_le (targets_evaluated R hs nz)
        (small.trans (lo s (fun e => nz (by rw [e,zero_dotProduct]))))
    have dw : finrank K W = 2 := le_antisymm small
      ((lo h (fun e => hp (by rw [e,zero_dotProduct]))).trans (Submodule.finrank_mono (eq h hm hp).le))
    refine ⟨_,dw,?_⟩
    intro s hs
    by_cases nz : s ⬝ᵥ p = 0
    · have ne : (s+h) ⬝ᵥ p ≠ 0 := by rw [add_dotProduct,nz,zero_add];exact hp
      intro w hw
      have a : simple K Y (s+h) w ∈ R := (eq _ (U.add_mem hs hm) ne).ge hw
      have b : simple K Y h w ∈ R := (eq _ hm hp).ge hw
      rw [map_add,LinearMap.add_apply] at a
      exact (R.add_mem_iff_left b).mp a
    exact (eq s hs nz).ge
  push Not at var
  have same := var _ hg go
  have bound := step.1
  rw [← same] at bound
  have low := lo f fn
  refine ⟨targets R f,by omega,?_⟩
  intro s hs
  by_cases h : s ∈ Submodule.span K {f}
  · obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    intro w hw
    change simple K Y (c • f) w ∈ R
    rw [map_smul,LinearMap.smul_apply]
    exact R.smul_mem _ hw
  exact (var _ hs h).le

end
end Length39.Three
#print axioms Length39.Three.slice_plane

/-! Two live slices suffice for a common plane of targets, and thus
for an eight-dimensional family of full maps into that plane. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K X] [FiniteDimensional K Y]
variable {f g h p x y : V K} {U : Submodule K (V K)}
  {R : Submodule K (V K →ₗ[K] Y)}


theorem common_target (R : Submodule K (V K →ₗ[K] Y))
    (xn : x ≠ 0) (yn : y ≠ 0)
    (off : y ∉ Submodule.span K {x})
    (dx : finrank K (cutMaps R x) ≤ 7) (dy : finrank K (cutMaps R y) ≤ 7)
    (lo : ∀ f, f ≠ 0 → 2 ≤ finrank K (targets R f)) :
    ∃ W : Submodule K Y, finrank K W = 2 ∧ ∀ f : V K, W ≤ targets R f := by
  obtain ⟨U,du,h⟩ := slice_plane R xn dx lo
  obtain ⟨V',dv,t⟩ := slice_plane R yn dy lo
  obtain ⟨f,hf,fn,g,hg,go⟩ := sample_pair _ (intersection_two xn yn)
  have cap := (pair_budget R xn dx lo hf.1 hg.1 fn go).1
  have eq : U = V' := by
    have sing (v : V K) (hx : v ∈ coordinateHyperplane x) (hy : v ∈ coordinateHyperplane y)
        (d : finrank K (targets R v) ≤ 2) : U = V' :=
      (Submodule.eq_of_le_of_finrank_le (h _ hx) (d.trans du.ge)).trans
        (Submodule.eq_of_le_of_finrank_le (t _ hy) (d.trans dv.ge)).symm
    by_cases d : finrank K (targets R f) ≤ 2
    · exact sing _ hf.1 hf.2 d
    exact sing _ hg.1 hg.2 (by omega)
  subst V'
  have cover : coordinateHyperplane x ⊔ coordinateHyperplane y = ⊤ := by
    obtain ⟨v,vy,vx⟩ := separate_row _ _ off
    have strict : coordinateHyperplane y < coordinateHyperplane x ⊔ coordinateHyperplane y :=
      lt_of_le_not_ge le_sup_right (fun back => vy (back
        ((show coordinateHyperplane x ≤ coordinateHyperplane x ⊔ coordinateHyperplane y from le_sup_left)
          (vx _ (Submodule.subset_span (Set.mem_singleton _))))))
    have d := Submodule.finrank_lt_finrank_of_lt strict
    have e := hyper_dim _ yn
    have cap := (coordinateHyperplane x ⊔ coordinateHyperplane y).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at cap
    apply Submodule.eq_top_of_finrank_eq
    rw [show finrank K (V K) = 4 by simp [V]]
    omega
  refine ⟨U,du,?_⟩
  intro v w hw
  obtain ⟨s,hs,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ coordinateHyperplane x ⊔ coordinateHyperplane y by rw [cover];trivial)
  change simple K Y (s+b) w ∈ R
  rw [map_add,LinearMap.add_apply]
  exact R.add_mem (h _ hs hw) (t _ hb hw)

abbrev mapsInto (W : Submodule K Y) :=
  (LinearMap.compRight (M:=V K) K W.subtype).range

omit [FiniteDimensional K Y] in
theorem into_dim (W : Submodule K Y) :
    finrank K (mapsInto W) = 4 * finrank K W := by
  let T := LinearMap.compRight (M:=V K) K W.subtype
  have inj : Function.Injective T := by
    intro u v e
    apply LinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun e x)
  unfold mapsInto
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap,
    show finrank K (V K) = 4 by simp [V]]

omit [FiniteDimensional K Y] in
theorem includes_maps (R : Submodule K (V K →ₗ[K] Y))
    (W : Submodule K Y) (wide : ∀ f : V K, W ≤ targets R f) :
    mapsInto W ≤ R := by
  rintro _ ⟨F,rfl⟩
  have eq : W.subtype.comp F =
      ∑ i : Fin 4, simple K Y (Pi.single i 1) (F (Pi.single i 1)).val := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp_rw [simple_apply,single_dotProduct,one_mul]
    let b := Pi.basisFun K (Fin 4)
    have e := b.sum_repr x
    simp only [b,Pi.basisFun_repr,Pi.basisFun_apply] at e
    have h := congrArg (W.subtype.comp F) e
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  change W.subtype.comp F ∈ R
  rw [eq]
  exact Submodule.sum_mem _ (fun i _ => wide _ (F (Pi.single i 1)).property)

end
end Length39.Three
#print axioms Length39.Three.common_target
#print axioms Length39.Three.includes_maps
