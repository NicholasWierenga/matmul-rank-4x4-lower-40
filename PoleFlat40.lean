module

public import Pole40
public import FlatProportional40

@[expose] public section

/-! In the case of a two-dimensional image, a parameter derivative
proportional to the original parameter preserves both its kernel and image. -/
namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p z c : V K} {α : Dual K H} {i : H}

namespace FixedRank

abbrev Stable (T : H →ₗ[K] End K (V K)) (i : H) :=
  ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) →
    ∀ h, Motion δ T i h → h ∈ Submodule.span K {i}

abbrev Fixed (T : H →ₗ[K] End K (V K)) (p : V K) :=
  ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) → ∃ t : K, δ ∘ p = t • p

abbrev Preserves (T : H →ₗ[K] End K (V K)) (α : Dual K H) :=
  ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) →
    ∀ h h', Motion δ T h h' → α h = 0 → α h' = 0

omit [IsAlgClosed K] in
theorem through {x : V K} (free : FreeOver (coefficients T) f)
    (xn : x ≠ 0) (fx : f ⬝ᵥ x = 0) :
    ∃ δ : Derivation ℚ K K, (∀ c ∈ coefficients T, δ c = 0) ∧ f ⬝ᵥ (δ ∘ x) ≠ 0 := by
  obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ xn
  obtain ⟨δ,zero,df⟩ := free q
  refine ⟨δ,zero,?_⟩
  intro z
  have e := diff_dot δ f x
  rw [fx,map_zero,show δ ∘ f = q from funext df,hq,z,add_zero] at e
  exact zero_ne_one e

omit [IsAlgClosed K] in
theorem move_ker (stable : Stable T i) {δ : Derivation ℚ K K}
    (zero : ∀ c ∈ coefficients T, δ c = 0) (x : V K) (hx : x ∈ (T i).ker) :
    δ ∘ x ∈ (T i).ker := by
  obtain ⟨h,dh⟩ := motion i zero
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp (stable δ zero h dh)
  have e := first dh x hx
  rw [map_smul,LinearMap.smul_apply,LinearMap.mem_ker.mp hx,smul_zero,zero_add] at e
  exact e

omit [IsAlgClosed K] in
theorem move_range (stable : Stable T i) {δ : Derivation ℚ K K}
    (zero : ∀ c ∈ coefficients T, δ c = 0) (x : V K) (hx : x ∈ (T i).range) :
    δ ∘ x ∈ (T i).range := by
  obtain ⟨h,dh⟩ := motion i zero
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp (stable δ zero h dh)
  obtain ⟨v,rfl⟩ := hx
  rw [dh,map_smul,LinearMap.smul_apply]
  exact (T i).range.add_mem ((T i).range.smul_mem r ⟨_,rfl⟩) ⟨_,rfl⟩

omit [IsAlgClosed K] in
theorem all_motion (stable : Stable T i) {δ : Derivation ℚ K K}
    (zero : ∀ c ∈ coefficients T, δ c = 0) (inside : (T.flip y).range ≤ (T i).range)
    (h : H) : T h (δ ∘ y) ∈ (T i).range := by
  obtain ⟨k,dk⟩ := motion h zero
  have e := move_range stable zero (T h y) (inside ⟨h,rfl⟩)
  rw [dk] at e
  exact ((T i).range.add_mem_iff_right (show T k y ∈ (T i).range from inside ⟨k,rfl⟩)).mp e

end FixedRank
end
end Length39.Four.Relations.Pole

#print axioms Length39.Four.Relations.Pole.FixedRank.all_motion

namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p z c : V K} {α : Dual K H} {i : H}

namespace FixedRank


omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K H] in
theorem to_null (Z : Pole T f y b l α i) (read : ∀ h, c ⬝ᵥ T h y = α h)
    (pe : ∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v)
    (v : V K) (fv : f ⬝ᵥ v = 0) (pv : p ⬝ᵥ v = 0) :
    c ⬝ᵥ T i v = 0 := by
  obtain ⟨j,hj,e⟩ := Z.line v fv ((pe v fv).symm.trans pv)
  rw [e,read,hj]

theorem restricted_nonzero (Z : Pole T f y b l α i) (P : Physical T)
    (gen : Typical T f) (rank : finrank K (T i).range = 2)
    (read : ∀ h, c ⬝ᵥ T h y = α h) :
    ∃ v : V K, f ⬝ᵥ v = 0 ∧ c ⬝ᵥ T i v ≠ 0 := by
  have lo := P.preserve_two gen.free rank.ge
  have sub : (restrict f (T i)).range ≤ (T.flip y).range := by
    rintro _ ⟨v,rfl⟩
    exact Z.plane v.val v.property
  have eq := Submodule.eq_of_le_of_finrank_le sub (Z.size.le.trans lo)
  obtain ⟨h,hh⟩ := DFunLike.ne_iff.mp Z.an
  obtain ⟨v,hv⟩ := eq.ge (show T h y ∈ (T.flip y).range from ⟨h,rfl⟩)
  exact ⟨v.val,v.property,fun e => hh ((read h).symm.trans
    ((congrArg (fun z => c ⬝ᵥ z) hv.symm).trans e))⟩

theorem kernel_witness (Z : Pole T f y b l α i) (P : Physical T)
    (gen : Typical T f) (rank : finrank K (T i).range = 2)
    (read : ∀ h, c ⬝ᵥ T h y = α h)
    (pe : ∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v) :
    ∃ x : V K, x ≠ 0 ∧ x ∈ (T i).ker ∧ f ⬝ᵥ x = 0 ∧ p ⬝ᵥ x = 0 := by
  let D := (T i).ker ⊓ coordinateHyperplane f
  have dn : D ≠ ⊥ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (T i).ker (coordinateHyperplane f)
    have t := (T i).finrank_range_add_finrank_ker
    have q : finrank K (coordinateHyperplane f : Submodule K (V K)) = 3 :=
      Nat.add_right_cancel (hyper_dim f Z.fn)
    have s := ((T i).ker ⊔ coordinateHyperplane f).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at t s
    rw [q] at h
    rw [rank] at t
    apply Submodule.one_le_finrank_iff.mp
    unfold D
    omega
  obtain ⟨x,hx,xn⟩ := D.ne_bot_iff.mp dn
  have fx : f ⬝ᵥ x = 0 := hx.2
  refine ⟨x,xn,hx.1,fx,?_⟩
  by_contra px
  obtain ⟨v,fv,nz⟩ := restricted_nonzero Z P gen rank read
  let r := (p ⬝ᵥ v) / (p ⬝ᵥ x)
  have h := to_null Z read pe (v-r • x)
    (by rw [dotProduct_sub,dotProduct_smul,fx,fv,smul_zero,sub_zero])
    (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ px,sub_self])
  rw [map_sub,map_smul,show T i x = 0 from hx.1,smul_zero,sub_zero] at h
  exact nz h

theorem broad_null (Z : Pole T f y b l α i) (P : Physical T)
    (gen : Typical T f) (rank : finrank K (T i).range = 2)
    (read : ∀ h, c ⬝ᵥ T h y = α h)
    (pe : ∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v)
    (stable : Stable T i) (pg : Fixed T p) (v : V K) (pv : p ⬝ᵥ v = 0) :
    c ⬝ᵥ T i v = 0 := by
  obtain ⟨x,xn,kx,fx,px⟩ := kernel_witness Z P gen rank read pe
  obtain ⟨δ,zero,nz⟩ := through gen.free xn fx
  have k : T i (δ ∘ x) = 0 := move_ker stable zero _ kx
  obtain ⟨a,ha⟩ := pg δ zero
  have q := diff_dot δ p x
  rw [px,map_zero,ha,smul_dotProduct,px,smul_zero,zero_add] at q
  let r := (f ⬝ᵥ v) / (f ⬝ᵥ (δ ∘ x))
  have h := to_null Z read pe (v-r • (δ ∘ x))
    (by rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self])
    (by rw [dotProduct_sub,dotProduct_smul,← q,pv,smul_zero,sub_zero])
  rw [map_sub,map_smul,k,smul_zero,sub_zero] at h
  exact h

end FixedRank
end
end Length39.Four.Relations.Pole

#print axioms Length39.Four.Relations.Pole.FixedRank.broad_null

namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p z c : V K} {α : Dual K H} {i : H}

namespace FixedRank


omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K H] in
theorem line_size (Z : Pole T f y b l α i) (read : ∀ h, c ⬝ᵥ T h y = α h) :
    finrank K ((T.flip y).range ⊓ coordinateHyperplane c : Submodule K (V K)) ≤ 1 := by
  have strict : (T.flip y).range ⊓ coordinateHyperplane c < (T.flip y).range := by
    apply lt_of_le_not_ge inf_le_left
    intro back
    apply Z.an
    apply LinearMap.ext
    intro h
    rw [← read]
    exact (back (show T h y ∈ (T.flip y).range from ⟨h,rfl⟩)).2
  exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt strict).trans_eq Z.size)

omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K H] in
theorem on_line (Z : Pole T f y b l α i) (read : ∀ h, c ⬝ᵥ T h y = α h)
    (iy : T i y ≠ 0) (ai : α i = 0) (h : H) (ah : α h = 0) :
    ∃ r : K, T (h-r • i) y = 0 := by
  let L := (T.flip y).range ⊓ coordinateHyperplane c
  have m : T i y ∈ L := ⟨⟨i,rfl⟩,(read i).trans ai⟩
  have e : Submodule.span K {T i y} = L := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
    (by rw [finrank_span_singleton iy];exact line_size Z read)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (e.ge
    (show T h y ∈ L from ⟨⟨h,rfl⟩,(read h).trans ah⟩))
  exact ⟨r,by rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hr,sub_self]⟩

theorem nonzero (Z : Pole T f y b l α i) (P : Physical T)
    (gen : Typical T f) (rank : finrank K (T i).range = 2) (stable : Stable T i)
    {δ : Derivation ℚ K K} (zero : ∀ d ∈ coefficients T, δ d = 0)
    (nz : f ⬝ᵥ (δ ∘ y) ≠ 0) : T i y ≠ 0 := by
  intro iy
  let L := Submodule.span K {y} ⊔ Submodule.span K {δ ∘ y}
  have out : δ ∘ y ∉ Submodule.span K {y} := by
    intro m
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp m
    exact nz (by rw [← e,dotProduct_smul,Z.fy,smul_zero])
  have dim : finrank K L = 2 := by
    rw [show L = _ from rfl,Submodule.finrank_sup_span_singleton out,finrank_span_singleton Z.yn]
  have sub : L ≤ (T i).ker := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr iy)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (move_ker stable zero y iy))
  have eq : L = (T i).ker := Submodule.eq_of_le_of_finrank_le sub (by
    have k := (T i).finrank_range_add_finrank_ker
    rw [rank,show finrank K (V K) = 4 by simp [V]] at k
    omega)
  apply P.no_compression i Z.inn rank.le
  intro h
  have inside := (Z.has_image P gen rank).le
  have le : L ≤ (T i).range.comap (T h) := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show T h y ∈ (T i).range from inside ⟨h,rfl⟩))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (all_motion stable zero inside h))
  exact fun _ hx => le (eq.ge hx)

omit [IsAlgClosed K] in
theorem null_derivative (Z : Pole T f y b l α i)
    (read : ∀ h, c ⬝ᵥ T h y = α h) (ag : Preserves T α)
    {δ : Derivation ℚ K K} (zero : ∀ d ∈ coefficients T, δ d = 0)
    (iy : T i y ≠ 0) (ai : α i = 0) (kill : c ⬝ᵥ T i (δ ∘ y) = 0) :
    ∀ h : H, α h = 0 → c ⬝ᵥ T h (δ ∘ y) = 0 := by
  intro h ah
  obtain ⟨r,e⟩ := on_line Z read iy ai h ah
  obtain ⟨j,dj⟩ := motion (h-r • i) zero
  have aj := ag δ zero _ _ dj (Z.kernel _ e)
  have d := first dj y e
  have z := congrArg (fun x => c ⬝ᵥ x) d
  change c ⬝ᵥ (T j y + T (h-r • i) (δ ∘ y)) = c ⬝ᵥ (0 : V K) at z
  rw [dotProduct_add,read,aj,zero_add,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,dotProduct_sub,dotProduct_smul,kill,smul_zero,sub_zero,dotProduct_zero] at z
  exact z

end FixedRank
end
end Length39.Four.Relations.Pole

#print axioms Length39.Four.Relations.Pole.FixedRank.null_derivative

namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p z c : V K} {α : Dual K H} {i : H}

namespace FixedRank


omit [CharZero K] [IsAlgClosed K] [FiniteDimensional K H] in
theorem low_eval (Z : Pole T f y b l α i) (P : Physical T)
    (read : ∀ h, c ⬝ᵥ T h y = α h)
    (nz : f ⬝ᵥ z ≠ 0)
    (inside : ∀ h, T h z ∈ (T.flip y).range)
    (kill : ∀ h, α h = 0 → c ⬝ᵥ T h z = 0) : False := by
  obtain ⟨h,hh⟩ := DFunLike.ne_iff.mp Z.an
  change α h ≠ 0 at hh
  let r := (c ⬝ᵥ T h z) / α h
  let v := z-r • y
  have vn : v ≠ 0 := by
    intro h
    apply nz
    rw [sub_eq_zero.mp h,dotProduct_smul,Z.fy,smul_zero]
  have sub : (T.flip v).range ≤ (T.flip y).range ⊓ coordinateHyperplane c := by
    rintro _ ⟨k,rfl⟩
    have e := kill (k-(α k / α h) • h)
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hh,sub_self])
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,sub_eq_zero] at e
    change T k (z-r • y) ∈ _
    rw [map_sub,map_smul]
    refine ⟨(T.flip y).range.sub_mem (inside k) ((T.flip y).range.smul_mem r ⟨k,rfl⟩),?_⟩
    change c ⬝ᵥ (T k z - r • T k y) = 0
    rw [dotProduct_sub,dotProduct_smul,read,smul_eq_mul,e]
    unfold r
    ring
  have h := (P.high v vn).trans ((Submodule.finrank_mono sub).trans (line_size Z read))
  contradiction

theorem contradiction (Z : Pole T f y b l α i) (P : Physical T)
    (gen : Typical T f) (rank : finrank K (T i).range = 2)
    (stable : Stable T i) (ag : Preserves T α)
    (pe : ∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v)
    (pg : Fixed T p) : False := by
  obtain ⟨δ,zero,nz⟩ := through gen.free Z.yn Z.fy
  obtain ⟨c,read⟩ := Z.read
  have py := (pe y Z.fy).trans Z.ly
  have ai := (read i).symm.trans (to_null Z read pe y Z.fy py)
  obtain ⟨r,hr⟩ := pg δ zero
  have d := diff_dot δ p y
  rw [py,map_zero,hr,smul_dotProduct,py,smul_zero,zero_add] at d
  have kill := broad_null Z P gen rank read pe stable pg _ d.symm
  have iy := nonzero Z P gen rank stable zero nz
  have inside := Z.has_image P gen rank
  exact low_eval Z P read nz (fun h => inside.ge (all_motion stable zero inside.le h))
    (null_derivative Z read ag zero iy ai kill)

end FixedRank
end
end Length39.Four.Relations.Pole

#print axioms Length39.Four.Relations.Pole.FixedRank.contradiction

namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p z c : V K} {α : Dual K H} {i : H}




theorem flat_absurd (Z : Pole T f y b l α i) (P : Physical T)
    (gen : Typical T f) (cover : Covers T) (rank : finrank K (T i).range = 2)
    (p : V K)
    (ag : ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) →
      ∀ h h', (∀ v : V K, δ ∘ T h v = T h' v + T h (δ ∘ v)) → α h = 0 → α h' = 0)
    (pe : ∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v)
    (pg : ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) →
      ∃ t : K, δ ∘ p = t • p) : False :=
  FixedRank.contradiction Z P gen rank (Z.flat_proportional P gen cover rank) ag pe pg

end
end Length39.Four.Relations.Pole
#print axioms Length39.Four.Relations.Pole.flat_absurd
