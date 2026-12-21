module

public import Pole40
public import PhysicalDiff40

@[expose] public section

/-! Motion of a two-dimensional image under a derivation. The equations
on a kernel vector up to order three constrain the images of the first
two derivatives of the operator. -/
namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K] {H : Type*} [AddCommGroup H] [Module K H]
  [FiniteDimensional K H] {T : H →ₗ[K] End K (V K)}
  {f y b l : V K} {α : Dual K H} {i h k j : H}
variable [CharZero K] {δ : Derivation ℚ K K}


abbrev Motion (δ : Derivation ℚ K K) (T : H →ₗ[K] End K (V K)) (i h : H) :=
  ∀ v : V K, δ ∘ T i v = T h v + T i (δ ∘ v)

theorem vadd (δ : Derivation ℚ K K) (x y : V K) :
    δ ∘ (x+y) = (δ ∘ x) + (δ ∘ y) :=
  funext fun _ => δ.map_add _ _

theorem vzero (δ : Derivation ℚ K K) :
    δ ∘ (0 : V K) = 0 := funext fun _ => δ.map_zero

omit [FiniteDimensional K H] in
theorem first (dh : Motion δ T i h) (x : V K) (hx : x ∈ (T i).ker) :
    T h x + T i (δ ∘ x) = 0 := by
  rw [← dh,LinearMap.mem_ker.mp hx,vzero]

omit [FiniteDimensional K H] in
theorem second (dh : Motion δ T i h) (dk : Motion δ T h k)
    (x : V K) (hx : x ∈ (T i).ker) :
    T k x + (T h (δ ∘ x) + T h (δ ∘ x)) + T i (δ ∘ (δ ∘ x)) = 0 := by
  have eq := congrArg (fun v : V K => δ ∘ v) (first dh x hx)
  change δ ∘ (T h x + T i (δ ∘ x)) = δ ∘ (0 : V K) at eq
  rwa [vadd,dk,dh,vzero,← add_assoc,add_assoc (T k x)] at eq

omit [FiniteDimensional K H] in
theorem third (dh : Motion δ T i h) (dk : Motion δ T h k) (dj : Motion δ T k j)
    (x : V K) (hx : x ∈ (T i).ker) :
    T j x + (3:K) • T k (δ ∘ x) + (3:K) • T h (δ ∘ (δ ∘ x)) +
      T i (δ ∘ (δ ∘ (δ ∘ x))) = 0 := by
  have eq := congrArg (fun v : V K => δ ∘ v) (second dh dk x hx)
  rw [vadd,vadd,vadd,dj,dk,dh,vzero] at eq
  refine Eq.trans ?_ eq
  rw [show (3:K) = 2 + 1 by norm_num,add_smul,add_smul,two_smul,two_smul,one_smul,one_smul]
  abel

omit [FiniteDimensional K H] in
theorem first_sub (dh : Motion δ T i h) (x : V K) (hx : x ∈ (T i).ker) :
    T h x ∈ (T i).range :=
  ⟨-(δ ∘ x),by rw [map_neg,eq_neg_of_add_eq_zero_left (first dh x hx)]⟩

theorem lift_motion (P : Physical T) (ni : i ≠ 0) (nh : h ∉ Submodule.span K {i})
    (rank : finrank K (T i).range = 2) (dh : Motion δ T i h) (u : V K) :
    ∃ x ∈ (T i).ker, u - δ ∘ x ∈ (T i).ker := by
  let W := (T i).ker
  let A := (T h).domRestrict W
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x e
    apply Subtype.ext
    change x.val = 0
    by_contra xn
    have eq := P.kernel ni xn (LinearMap.mem_ker.mp x.property)
    exact nh (eq.le (show h ∈ (T.flip x.val).ker from e))
  have sub : A.range ≤ (T i).range := by
    rintro _ ⟨x,rfl⟩
    exact first_sub dh _ x.property
  have eq : A.range = (T i).range := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearMap.finrank_range_of_inj inj]
    have e := (T i).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at e
    unfold W
    omega)
  obtain ⟨x,hx⟩ := eq.ge (show T i (-u) ∈ (T i).range from ⟨_,rfl⟩)
  refine ⟨x.val,x.property,?_⟩
  change T h x.val = T i (-u) at hx
  rw [eq_neg_of_add_eq_zero_left (first dh _ x.property),map_neg,neg_inj] at hx
  rw [LinearMap.mem_ker,map_sub,hx,sub_self]

theorem first_into (P : Physical T) (ni : i ≠ 0) (nh : h ∉ Submodule.span K {i})
    (rank : finrank K (T i).range = 2) (dh : Motion δ T i h) (dk : Motion δ T h k)
    {W : Submodule K (V K)} (ai : (T i).range ≤ W) (ek : (T i).ker.map (T k) ≤ W) :
    (T h).range ≤ W := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,hx,hux⟩ := lift_motion P ni nh rank dh u
  have initial := ai (first_sub dh _ hux)
  rw [map_sub] at initial
  have last : T i (δ ∘ (δ ∘ x)) ∈ W := ai ⟨_,rfl⟩
  have e := second dh dk x hx
  have sum := (W.add_mem_iff_left last).mp
    (show _ ∈ W from e.symm ▸ W.zero_mem)
  have double := (W.add_mem_iff_right (ek ⟨x,hx,rfl⟩)).mp sum
  rw [← two_smul K] at double
  exact (W.sub_mem_iff_left ((W.smul_mem_iff (two_ne_zero : (2:K) ≠ 0)).mp double)).mp initial

theorem second_into (P : Physical T) (ni : i ≠ 0) (nh : h ∉ Submodule.span K {i})
    (rank : finrank K (T i).range = 2)
    (dh : Motion δ T i h) (dk : Motion δ T h k) (dj : Motion δ T k j)
    {W : Submodule K (V K)} (ai : (T i).range ≤ W) (di : (T h).range ≤ W)
    (ek : (T i).ker.map (T k) ≤ W) (fk : (T i).ker.map (T j) ≤ W) :
    (T k).range ≤ W := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨x,hx,hux⟩ := lift_motion P ni nh rank dh u
  have initial : T k (u - δ ∘ x) ∈ W := ek ⟨_,hux,rfl⟩
  rw [map_sub] at initial
  have e := third dh dk dj x hx
  have a : T i (δ ∘ (δ ∘ (δ ∘ x))) ∈ W := ai ⟨_,rfl⟩
  have b : T h (δ ∘ (δ ∘ x)) ∈ W := di ⟨_,rfl⟩
  have c : T j x ∈ W := fk ⟨_,hx,rfl⟩
  have three : (3:K) • T k (δ ∘ x) ∈ W := by
    apply (W.add_mem_iff_right c).mp
    apply (W.add_mem_iff_left (W.smul_mem (3:K) b)).mp
    apply (W.add_mem_iff_left a).mp
    rw [e]
    exact W.zero_mem
  have member := (W.smul_mem_iff (show (3:K) ≠ 0 by norm_num)).mp three
  exact (W.sub_mem_iff_left member).mp initial

omit [CharZero K] in
theorem from_basis (P : Physical T) (ni : i ≠ 0) (nh : h ∉ Submodule.span K {i})
    (base : Submodule.span K {i} ⊔ Submodule.span K {h} ≤ flat T i)
    (nk : k ∉ flat T i)
    {W : Submodule K (V K)} (v : V K) (a : T i v ∈ W) (d : T h v ∈ W) (e : T k v ∈ W)
    (j : H) : T j v ∈ W := by
  let B := Submodule.span K {i} ⊔ Submodule.span K {h}
  have out : k ∉ B := fun m => nk (base m)
  have eq : B ⊔ Submodule.span K {k} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton out]
    unfold B
    rw [Submodule.finrank_sup_span_singleton nh,finrank_span_singleton ni,P.dim]
  have incl : B ⊔ Submodule.span K {k} ≤ W.comap (T.flip v) :=
    sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr a)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr d))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
  exact incl (eq.ge (show j ∈ (⊤ : Submodule K H) from trivial))

theorem span_all (P : Physical T) (cover : Covers T)
    (ni : i ≠ 0) (nh : h ∉ Submodule.span K {i}) (rank : finrank K (T i).range = 2)
    (dh : Motion δ T i h) (dk : Motion δ T h k) (dj : Motion δ T k j)
    (fail : ¬ (T h).range ≤ (T i).range) :
    (T i).range ⊔ (T i).ker.map (T k) = ⊤ := by
  let W := (T i).range ⊔ (T i).ker.map (T k)
  have ai : (T i).range ≤ W := le_sup_left
  have ek : (T i).ker.map (T k) ≤ W := le_sup_right
  have di : (T h).range ≤ W := first_into P ni nh rank dh dk ai ek
  have base : Submodule.span K {i} ⊔ Submodule.span K {h} ≤ flat T i :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (in_flat.mpr (fun v => ⟨v.val,rfl⟩)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (in_flat.mpr (fun v => first_sub dh v.val v.property)))
  have out : k ∉ flat T i := by
    intro m
    apply fail
    apply first_into P ni nh rank dh dk le_rfl
    rintro _ ⟨v,hv,rfl⟩
    exact in_flat.mp m ⟨v,hv⟩
  have fk : (T i).ker.map (T j) ≤ W := by
    rintro _ ⟨v,hv,rfl⟩
    exact from_basis P ni nh base out v (ai ⟨_,rfl⟩) (di ⟨_,rfl⟩) (ek ⟨v,hv,rfl⟩) j
  have ei := second_into P ni nh rank dh dk dj ai di ek fk
  apply top_unique
  intro v _
  by_contra nv
  obtain ⟨q,nq,ann⟩ := separate_row W v nv
  obtain ⟨m,x,bad⟩ := cover q (fun e => nq (by rw [e,dotProduct_zero]))
  exact bad ((dotProduct_comm _ _).trans (ann _ (from_basis P ni nh base out x
    (ai ⟨_,rfl⟩) (di ⟨_,rfl⟩) (ei ⟨_,rfl⟩) m)))

omit [CharZero K] [FiniteDimensional K H] in
theorem independent_mod (rank : finrank K (T i).range = 2)
    (eq : (T i).range ⊔ (T i).ker.map (T k) = ⊤)
    (v : V K) (hv : v ∈ (T i).ker) (ev : T k v ∈ (T i).range) : v = 0 := by
  let A := T i
  let E := T k
  have sum := Submodule.finrank_sup_add_finrank_inf_eq A.range (A.ker.map E)
  have dim := A.finrank_range_add_finrank_ker
  have cnt := count_kernel E A.ker
  change A.range ⊔ A.ker.map E = ⊤ at eq
  change finrank K A.range = 2 at rank
  rw [eq,finrank_top,show finrank K (V K) = 4 by simp [V]] at sum
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  have dis : A.range ⊓ A.ker.map E = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have nz : A.ker ⊓ E.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have zero : E v = 0 := dis.le ⟨ev,⟨v,hv,rfl⟩⟩
  exact nz.le ⟨hv,zero⟩

theorem has_image [IsAlgClosed K] (Z : Pole T f y b l α i)
    (P : Physical T) (gen : Typical T f) (rank : finrank K (T i).range = 2) :
    (T.flip y).range = (T i).range := by
  have hi := P.preserve_two gen.free rank.ge
  have le : (restrict f (T i)).range ≤ (T.flip y).range := by
    rintro _ ⟨u,rfl⟩
    exact Z.plane u.val u.property
  have sub : (restrict f (T i)).range ≤ (T i).range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le le (Z.size.le.trans hi)).symm.trans
    (Submodule.eq_of_le_of_finrank_le sub (rank.le.trans hi))

theorem flat_moves [IsAlgClosed K] (Z : Pole T f y b l α i)
    (P : Physical T) (gen : Typical T f) (cover : Covers T)
    (rank : finrank K (T i).range = 2) (δ : Derivation ℚ K K)
    (zero : ∀ c ∈ coefficients T, δ c = 0)
    (h : H) (dh : ∀ v, δ ∘ T i v = T h v + T i (δ ∘ v)) :
    (T h).range ≤ (T i).range := by
  by_cases nh : h ∈ Submodule.span K {i}
  · obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp nh
    rintro _ ⟨x,rfl⟩
    rw [map_smul,LinearMap.smul_apply]
    exact (T i).range.smul_mem t ⟨x,rfl⟩
  by_contra fail
  obtain ⟨k,dk⟩ := motion h zero
  obtain ⟨j,dj⟩ := motion k zero
  have span := span_all P cover Z.inn nh rank dh dk dj fail
  have at_y (u : H) : T u y ∈ (T i).range :=
    (Z.has_image P gen rank).le ⟨u,rfl⟩
  obtain ⟨x,hx,hyx⟩ := lift_motion P Z.inn nh rank dh y
  have dxy := first_sub dh _ hyx
  rw [map_sub] at dxy
  have dx : T h (δ ∘ x) ∈ (T i).range := ((T i).range.sub_mem_iff_right (at_y h)).mp dxy
  have ex : T k x ∈ (T i).range := by
    apply ((T i).range.add_mem_iff_left ((T i).range.add_mem dx dx)).mp
    apply ((T i).range.add_mem_iff_left
      (show T i (δ ∘ (δ ∘ x)) ∈ (T i).range from ⟨_,rfl⟩)).mp
    rw [second dh dk x hx]
    exact Submodule.zero_mem _
  have xe := independent_mod rank span x hx ex
  rw [xe,vzero,sub_zero] at hyx
  exact Z.yn (independent_mod rank span y hyx (at_y k))

end
end Length39.Four.Relations.Pole
#print axioms Length39.Four.Relations.Pole.flat_moves

