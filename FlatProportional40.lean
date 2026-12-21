module

public import FlatMoves40

@[expose] public section

/-! A second member with the same image would give a distinguished
plane of arguments. On this plane each nonzero evaluation fills that
image. Its kernel cannot be constant on a pencil. -/
namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K] {H : Type*} [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] {T : H →ₗ[K] End K (V K)}
  {f y b l : V K} {α : Dual K H} {i h k j : H}
variable {x z : V K}


abbrev jointPlane (T : H →ₗ[K] End K (V K)) (i : H) :=
  ⨅ j : H, (T i).range.comap (T j)

omit [FiniteDimensional K H] in
theorem in_joint : x ∈ jointPlane T i ↔ ∀ j : H, T j x ∈ (T i).range :=
  Submodule.mem_iInf _

structure Shared (T : H →ₗ[K] End K (V K)) (f y b l : V K) (α : Dual K H) (i : H) : Prop
    extends Pole T f y b l α i where
  phys : Physical T
  covers : Covers T
  rank : finrank K (T i).range = 2
  equal : (T.flip y).range = (T i).range
  image : ∀ j : H, α j = 0 → (T j).range ≤ (T i).range

omit [FiniteDimensional K H] in
theorem image_zero (Z : Pole T f y b l α i) (eq : (T.flip y).range = (T i).range)
    (sub : (T h).range ≤ (T i).range) : α h = 0 := by
  obtain ⟨v,hv,nv⟩ := Z.live
  obtain ⟨j,hj⟩ := eq.ge (sub (show T h v ∈ (T h).range from ⟨_,rfl⟩))
  change T j y = T h v at hj
  have e := Z.eq h v hv
  rw [← hj,Z.eq j _ Z.fy,Z.ly,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right nv

theorem alpha_dim (P : Physical T) (an : α ≠ 0) : finrank K α.ker ≤ 2 := by
  have pos := Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp an)
  have d := α.finrank_range_add_finrank_ker
  rw [P.dim] at d
  omega

theorem alpha_basis (P : Physical T) (an : α ≠ 0) (ni : i ≠ 0)
    (nh : h ∉ Submodule.span K {i}) (ai : α i = 0) (ah : α h = 0) :
    α.ker = Submodule.span K {i} ⊔ Submodule.span K {h} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ai)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ah))
  rw [Submodule.finrank_sup_span_singleton nh,finrank_span_singleton ni]
  exact alpha_dim P an

theorem sharing (Z : Pole T f y b l α i) (P : Physical T) (cover : Covers T)
    (rank : finrank K (T i).range = 2) (eq : (T.flip y).range = (T i).range)
    (nh : h ∉ Submodule.span K {i}) (sub : (T h).range ≤ (T i).range) :
    Shared T f y b l α i := by
  have basis := alpha_basis P Z.an Z.inn nh (Z.image_zero eq le_rfl) (Z.image_zero eq sub)
  refine ⟨Z,P,cover,rank,eq,?_⟩
  intro j aj
  rintro _ ⟨x,rfl⟩
  have incl : α.ker ≤ (T i).range.comap (T.flip x) := by
    rw [basis]
    exact sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (show T i x ∈ (T i).range from ⟨_,rfl⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (show T h x ∈ (T i).range from sub ⟨_,rfl⟩))
  exact incl (LinearMap.mem_ker.mpr aj)

omit [FiniteDimensional K H] in
theorem extend_one {W : Submodule K (V K)} (aj : α j ≠ 0) (jx : T j x ∈ W)
    (sub : ∀ h, α h = 0 → T h x ∈ W) (m : H) : T m x ∈ W := by
  have eq : α (m - (α m / α j) • j) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ aj,sub_self]
  have h := sub _ eq
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at h
  exact (W.sub_mem_iff_left (W.smul_mem _ jx)).mp h

namespace Shared
variable (A : Shared T f y b l α i)
include A

omit [FiniteDimensional K H] in
theorem full (xm : x ∈ jointPlane T i) (xn : x ≠ 0) :
    (T.flip x).range = (T i).range := by
  apply Submodule.eq_of_le_of_finrank_le _ (A.rank.le.trans (A.phys.high _ xn))
  rintro _ ⟨u,rfl⟩
  exact in_joint.mp xm u

omit [FiniteDimensional K H] in
theorem anchor : y ∈ jointPlane T i := in_joint.mpr (fun j => A.equal.le ⟨j,rfl⟩)

omit [FiniteDimensional K H] in
theorem extra : ∃ j, α j ≠ 0 := by
  by_contra! h
  exact A.an (LinearMap.ext h)

omit [FiniteDimensional K H] in
theorem covers_all (aj : α j ≠ 0) : (T i).range ⊔ (T j).range = ⊤ := by
  let W := (T i).range ⊔ (T j).range
  apply top_unique
  intro v _
  by_contra out
  obtain ⟨q,nq,off⟩ := separate_row W v out
  obtain ⟨m,x,bad⟩ := A.covers q (fun e => nq (by rw [e,dotProduct_zero]))
  have sub : ∀ h, α h = 0 → T h x ∈ W :=
    fun h ah => Submodule.mem_sup_left (A.image h ah ⟨_,rfl⟩)
  have jx : T j x ∈ W := Submodule.mem_sup_right (show T j x ∈ (T j).range from ⟨_,rfl⟩)
  exact bad ((dotProduct_comm _ _).trans (off _ (extend_one aj jx sub m)))

omit [FiniteDimensional K H] in
theorem plane_dim : finrank K (jointPlane T i) ≤ 2 := by
  obtain ⟨j,aj⟩ := A.extra
  let X := jointPlane T i
  have sub : X.map (T j) ≤ (T i).range ⊓ (T j).range := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨in_joint.mp hx j,⟨x,rfl⟩⟩
  have cost := Submodule.finrank_sup_add_finrank_inf_eq (T i).range (T j).range
  rw [A.covers_all aj,finrank_top,A.rank,show finrank K (V K) = 4 by simp [V]] at cost
  have d := (T j).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  have u := Submodule.finrank_mono sub
  have v := Submodule.finrank_mono (show X ⊓ (T j).ker ≤ (T j).ker from inf_le_right)
  have h := count_kernel (T j) X
  change finrank K X ≤ 2
  omega

theorem no_fixed_kernel [IsAlgClosed K] (jn : j ≠ 0)
    (zero : ∀ x ∈ jointPlane T i, T j x = 0) : finrank K (jointPlane T i) ≤ 1 := by
  let X := jointPlane T i
  let L := (T i).range
  obtain ⟨U,comp⟩ := Submodule.exists_isCompl (Submodule.span K {j})
  have d := Submodule.finrank_add_eq_of_isCompl comp
  rw [A.phys.dim,finrank_span_singleton jn] at d
  have du : finrank K U = 2 := by omega
  let _ : Nontrivial U := Module.nontrivial_of_finrank_pos (show 0 < finrank K U by omega)
  let F : U →ₗ[K] X →ₗ[K] L :=
    { toFun u := ((T u.val).domRestrict X).codRestrict L (fun v => in_joint.mp v.property _)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_add T u.val v.val) x.val)
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_smul T c v.val) x.val) }
  apply finrank_right_le_one_of_nonsingular_bilinear (du.trans A.rank.symm) F
  intro u v uv
  by_cases vn : v = 0
  · exact Or.inr vn
  have nv : v.val ≠ 0 := fun e => vn (Subtype.ext e)
  have kill : T u.val v.val = 0 := congrArg Subtype.val uv
  have eq := A.phys.kernel jn nv (zero _ v.property)
  have inU : u.val ∈ (Submodule.span K {j} ⊓ U : Submodule K H) :=
    ⟨eq.le (show u.val ∈ (T.flip v.val).ker from kill),u.property⟩
  exact Or.inl (Subtype.ext (comp.inf_eq_bot.le inU))

omit [FiniteDimensional K H] in
theorem nonconstant (xm : x ∈ jointPlane T i) (out : x ∉ Submodule.span K {y})
    {c : V K} (read : ∀ m, c ⬝ᵥ T m y = α m)
    (fixed : ∀ h, α h = 0 → c ⬝ᵥ T h x = 0) : False := by
  obtain ⟨j,aj⟩ := A.extra
  let t := (c ⬝ᵥ T j x) / α j
  let z := x - t • y
  have zn : z ≠ 0 := fun e => out (Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp e).symm⟩)
  have zm : z ∈ jointPlane T i := Submodule.sub_mem _ xm (Submodule.smul_mem _ t A.anchor)
  have jz : T j z ∈ coordinateHyperplane c := by
    change c ⬝ᵥ T j (x - t • y) = 0
    rw [map_sub,map_smul,dotProduct_sub,dotProduct_smul,read,smul_eq_mul,
      show t = (c ⬝ᵥ T j x) / α j from rfl,div_mul_cancel₀ _ aj,sub_self]
  have sub (m : H) (am : α m = 0) : T m z ∈ coordinateHyperplane c := by
    change c ⬝ᵥ T m (x-t • y) = 0
    rw [map_sub,map_smul,dotProduct_sub,dotProduct_smul,read,am,smul_zero,fixed _ am,sub_zero]
  obtain ⟨m,hm⟩ := (A.full zm zn).ge (A.equal.le (show T j y ∈ (T.flip y).range from ⟨j,rfl⟩))
  change T m z = T j y at hm
  have zero : c ⬝ᵥ T m z = 0 := extend_one aj jz sub m
  exact aj ((read j).symm.trans (by rw [← hm];exact zero))

end Shared
end
end Length39.Four.Relations.Pole
#print axioms Length39.Four.Relations.Pole.Shared.nonconstant

/-! A generic center makes the distinguished argument move across the
joint plane. Differentiating its unique kernel relation twice forces a
fixed row functional on that plane. -/
namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K] {H : Type*} [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] {T : H →ₗ[K] End K (V K)}
  {f y b l : V K} {α : Dual K H} {i h k j : H}
variable [CharZero K] {δ : Derivation ℚ K K}

namespace Shared
variable [IsAlgClosed K] (A : Shared T f y b l α i)
include A

theorem held (gen : Typical T f) (zero : ∀ c ∈ coefficients T, δ c = 0)
    (x : V K) (xm : x ∈ (T i).range) : δ ∘ x ∈ (T i).range := by
  obtain ⟨v,rfl⟩ := xm
  obtain ⟨m,dm⟩ := motion i zero
  have sub := A.toPole.flat_moves A.phys gen A.covers A.rank δ zero m dm
  rw [dm]
  exact Submodule.add_mem _ (sub ⟨v,rfl⟩) (show T i (δ ∘ v) ∈ (T i).range from ⟨_,rfl⟩)

theorem joint_held (gen : Typical T f) (zero : ∀ c ∈ coefficients T, δ c = 0)
    (x : V K) (xm : x ∈ jointPlane T i) : δ ∘ x ∈ jointPlane T i := by
  apply in_joint.mpr
  intro m
  obtain ⟨n,dn⟩ := motion m zero
  have mem := A.held gen zero _ (in_joint.mp xm m)
  rw [dn] at mem
  exact ((T i).range.add_mem_iff_right (in_joint.mp xm n)).mp mem

theorem alpha_held (gen : Typical T f) (zero : ∀ c ∈ coefficients T, δ c = 0)
    (am : α h = 0) (dm : Motion δ T h k) : α k = 0 := by
  apply A.toPole.image_zero A.equal
  rintro _ ⟨v,rfl⟩
  have sub := A.image _ am
  have mem := A.held gen zero _ (sub (show T h v ∈ (T h).range from ⟨_,rfl⟩))
  rw [dm] at mem
  exact ((T i).range.add_mem_iff_left
    (sub (show T h (δ ∘ v) ∈ (T h).range from ⟨_,rfl⟩))).mp mem

omit [IsAlgClosed K] in
theorem choose_direction (gen : Typical T f) :
    ∃ δ : Derivation ℚ K K, (∀ c ∈ coefficients T, δ c = 0) ∧
      δ ∘ y ∉ Submodule.span K {y} := by
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ A.yn
  obtain ⟨δ,zero,mov⟩ := gen.free v
  refine ⟨δ,zero,?_⟩
  intro bad
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp bad
  have e := diff_dot δ f y
  rw [show δ ∘ f = v from funext mov,hv,← hs,dotProduct_smul,A.fy,smul_zero,
    add_zero,map_zero] at e
  exact zero_ne_one e

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K H] in
theorem span_joint {x : V K} (xm : x ∈ jointPlane T i) (out : x ∉ Submodule.span K {y}) :
    jointPlane T i = Submodule.span K {y} ⊔ Submodule.span K {x} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr A.anchor)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr xm))
  rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton A.yn]
  exact A.plane_dim

theorem independent_relation (gen : Typical T f) (zero : ∀ c ∈ coefficients T, δ c = 0)
    (out : δ ∘ y ∉ Submodule.span K {y})
    (hn : h ≠ 0) (hy : T h y = 0) (dk : Motion δ T h k) :
    k ∉ Submodule.span K {h} := by
  intro m
  have ky : T k y = 0 := (A.phys.kernel hn A.yn hy).ge m
  have move := first dk y hy
  rw [ky,zero_add] at move
  have eq := A.span_joint (A.joint_held gen zero _ A.anchor) out
  have sub : jointPlane T i ≤ (T h).ker := by
    rw [eq]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr move)
  have low := A.no_fixed_kernel hn (fun _ hx => sub hx)
  rw [eq,Submodule.finrank_sup_span_singleton out,finrank_span_singleton A.yn] at low
  contradiction

theorem impossible (gen : Typical T f) : False := by
  have cost := (T.flip y).finrank_range_add_finrank_ker
  rw [A.size,A.phys.dim] at cost
  obtain ⟨h,hy,hn⟩ := (T.flip y).ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  change T h y = 0 at hy
  obtain ⟨δ,zero,out⟩ := A.choose_direction gen
  have xm := A.joint_held gen zero y A.anchor
  obtain ⟨k,dk⟩ := motion h zero
  obtain ⟨j,dj⟩ := motion k zero
  have ah := A.toPole.kernel _ hy
  have ak := A.alpha_held gen zero ah dk
  have aj := A.alpha_held gen zero ak dj
  have nk := A.independent_relation gen zero out hn hy dk
  have eq := alpha_basis A.phys A.an hn nk ah ak
  obtain ⟨c,read⟩ := A.read
  let L := coordinateHyperplane c
  have ch : T h (δ ∘ y) ∈ L := by
    have e := first dk y hy
    have a : T k y ∈ L := (read k).trans ak
    exact (L.add_mem_iff_right a).mp (e.symm ▸ L.zero_mem)
  have x2 : T h (δ ∘ (δ ∘ y)) ∈ L := by
    have sub : jointPlane T i ≤ L.comap (T h) := by
      rw [A.span_joint xm out]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (show T h y ∈ L from (read h).trans ah))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ch)
    exact sub (A.joint_held gen zero _ xm)
  have ck : T k (δ ∘ y) ∈ L := by
    have a : T j y ∈ L := (read j).trans aj
    apply (L.smul_mem_iff (two_ne_zero : (2:K) ≠ 0)).mp
    rw [two_smul]
    apply (L.add_mem_iff_right a).mp
    apply (L.add_mem_iff_left x2).mp
    rw [second dk dj y hy]
    exact L.zero_mem
  have sub : α.ker ≤ L.comap (T.flip (δ ∘ y)) := by
    rw [eq]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ch)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ck)
  exact A.nonconstant xm out read (fun _ e => sub (LinearMap.mem_ker.mpr e))

end Shared

theorem flat_proportional [IsAlgClosed K] (Z : Pole T f y b l α i)
    (P : Physical T) (gen : Typical T f) (cover : Covers T)
    (rank : finrank K (T i).range = 2) (δ : Derivation ℚ K K)
    (zero : ∀ c ∈ coefficients T, δ c = 0)
    (h : H) (dh : ∀ v, δ ∘ T i v = T h v + T i (δ ∘ v)) :
    h ∈ Submodule.span K {i} := by
  by_contra nh
  have sub := Z.flat_moves P gen cover rank δ zero h dh
  exact (Z.sharing P cover rank (Z.has_image P gen rank) nh sub).impossible gen

end
end Length39.Four.Relations.Pole
#print axioms Length39.Four.Relations.Pole.flat_proportional

