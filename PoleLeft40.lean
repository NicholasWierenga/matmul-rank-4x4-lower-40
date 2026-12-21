module

public import Pole40

@[expose] public section

/-! Differentiating the moving left relation on the common plane. -/
namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l : V K} {α : Dual K H} {i : H}
variable (Z : Pole T f y b l α i)
include Z

omit [FiniteDimensional K H] in
theorem restrict_eq {h : H} (ha : α h = 0) (r : V K) (hr : f ⬝ᵥ r = 1) (x : V K) :
    b ⬝ᵥ T h x = (f ⬝ᵥ x) * (b ⬝ᵥ T h r) := by
  have m := Z.eq h (x - (f ⬝ᵥ x) • r)
    (by rw [dotProduct_sub,dotProduct_smul,hr,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,ha,zero_mul] at m
  exact sub_eq_zero.mp m

theorem differentiate [CharZero K] (gen : Typical T f) (r : V K) (hr : f ⬝ᵥ r = 1)
    (g : V K) : ∃ w : V K, ∀ h, α h = 0 → ∀ v, f ⬝ᵥ v = 0 → l ⬝ᵥ v = 0 →
      w ⬝ᵥ T h v = (g ⬝ᵥ v) * (b ⬝ᵥ T h r) := by
  obtain ⟨δ,hd,df⟩ := gen.free g
  refine ⟨δ ∘ b,?_⟩
  intro h ha v hv hl
  obtain ⟨k,hk⟩ := motion h hd
  have dv := congrArg δ hv
  rw [diff_dot,map_zero,show δ ∘ f = g from funext df] at dv
  have val := congrArg δ (Z.eq h v hv)
  rw [diff_dot,Derivation.leibniz,ha,hl] at val
  simp only [zero_mul,add_zero,smul_eq_mul] at val
  rw [hk,dotProduct_add,Z.eq k v hv,hl,mul_zero,zero_add,Z.restrict_eq ha r hr,
    eq_neg_of_add_eq_zero_right dv,neg_mul,← sub_eq_add_neg] at val
  exact sub_eq_zero.mp val

omit [FiniteDimensional K H] in
theorem at_axis : α i = 0 := by
  obtain ⟨v,hv,lv⟩ := Z.live
  obtain ⟨h,hh⟩ := Z.plane v hv
  have q := Z.eq i v hv
  rw [← show T h y = T i v from hh,Z.eq h y Z.fy,Z.ly,mul_zero] at q
  exact (mul_eq_zero.mp q.symm).resolve_right lv

omit [FiniteDimensional K H] in
theorem image_small : finrank K (α.ker.map (T.flip y)) ≤ 1 := by
  have proper : α.ker.map (T.flip y) < (T.flip y).range := by
    apply lt_of_le_not_ge
    · rintro _ ⟨h,_,rfl⟩
      exact ⟨h,rfl⟩
    intro back
    obtain ⟨c,hc⟩ := Z.read
    apply Z.an
    apply LinearMap.ext
    intro h
    obtain ⟨j,hj,hj'⟩ := back (show T h y ∈ (T.flip y).range from ⟨h,rfl⟩)
    change T j y = T h y at hj'
    rw [← hc h,← hj',hc]
    exact hj
  exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt proper).trans_eq Z.size)

omit [FiniteDimensional K H] in
theorem into_small :
    (coordinateHyperplane f ⊓ coordinateHyperplane l : Submodule K (V K)).map (T i) ≤
      α.ker.map (T.flip y) := by
  rintro _ ⟨v,⟨hf,hl⟩,rfl⟩
  obtain ⟨h,hh⟩ := Z.plane v hf
  exact ⟨h,Z.van v hf hl h hh,hh⟩

omit [FiniteDimensional K H] in
theorem two_plane :
    2 ≤ finrank K ↥(coordinateHyperplane f ⊓ coordinateHyperplane l : Submodule K (V K)) := by
  obtain ⟨v,_,hn⟩ := Z.live
  have ln : l ≠ 0 := fun eq => hn (by rw [eq,zero_dotProduct])
  have e := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane f) (coordinateHyperplane l)
  have upper : finrank K ↥(coordinateHyperplane f ⊔ coordinateHyperplane l :
      Submodule K (V K)) ≤ 4 := (Submodule.finrank_le _).trans_eq (by simp [V])
  have a := hyper_dim _ Z.fn
  have b' := hyper_dim _ ln
  exact (show ∀ a b c d : ℕ, a+b=c+d → a≤4 → c+1=4 → d+1=4 → 2≤b by omega)
    _ _ _ _ e upper a b'

theorem axis_zero [CharZero K] (gen : Typical T f) (r : V K) (hr : f ⬝ᵥ r = 1) :
    b ⬝ᵥ T i r = 0 := by
  let S := (coordinateHyperplane f ⊓ coordinateHyperplane l : Submodule K (V K))
  have low : finrank K (S.map (T i)) ≤ 1 :=
    (Submodule.finrank_mono Z.into_small).trans Z.image_small
  have size : 2 ≤ finrank K S := Z.two_plane
  have cost := count_kernel (T i) S
  have nz : (S ⊓ (T i).ker : Submodule K (V K)) ≠ ⊥ := by
    apply Submodule.one_le_finrank_iff.mp
    exact (show ∀ a b c : ℕ, a+b=c → a≤1 → 2≤c → 1≤b by omega) _ _ _ cost low size
  obtain ⟨v,⟨⟨hf,hl⟩,hz⟩,vn⟩ := (Submodule.ne_bot_iff _).mp nz
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ vn
  obtain ⟨w,hw⟩ := Z.differentiate gen r hr g
  have hit := hw i Z.at_axis v hf hl
  rw [LinearMap.mem_ker.mp hz,dotProduct_zero,hg,one_mul] at hit
  exact hit.symm

theorem onto_small [CharZero K] [IsAlgClosed K] (P : Physical T) (gen : Typical T f)
    (nl : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range) :
    (coordinateHyperplane f ⊓ coordinateHyperplane l : Submodule K (V K)).map (T i) =
      α.ker.map (T.flip y) := by
  let S := (coordinateHyperplane f ⊓ coordinateHyperplane l : Submodule K (V K))
  let A := coordinateHyperplane f
  have rank : 2 ≤ finrank K (A.map (T i)) := by
    rw [← LinearMap.range_domRestrict]
    exact P.preserve_two gen.free (nl i Z.inn)
  have size : finrank K A + 1 = 4 := hyper_dim _ Z.fn
  have sub : S ⊓ (T i).ker ≤ A ⊓ (T i).ker := inf_le_inf inf_le_left le_rfl
  have high : 1 ≤ finrank K (S.map (T i)) :=
    (show ∀ a b c d e f : ℕ, a+b=c → d+e=f → e≤b → 2≤a → c+1=4 → 2≤f → 1≤d by omega)
      _ _ _ _ _ _ (count_kernel (T i) A) (count_kernel (T i) S) (Submodule.finrank_mono sub)
      rank size Z.two_plane
  exact Submodule.eq_of_le_of_finrank_le Z.into_small (Z.image_small.trans high)

theorem left_fixed [CharZero K] [IsAlgClosed K] (P : Physical T) (gen : Typical T f)
    (nl : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range) :
    ∀ h, α h = 0 → ∀ v, b ⬝ᵥ T h v = 0 := by
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ Z.fn
  rw [dotProduct_comm] at hr
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ Z.yn
  obtain ⟨w,hw⟩ := Z.differentiate gen r hr g
  intro h hh u
  have mem : T h y ∈ α.ker.map (T.flip y) := ⟨h,hh,rfl⟩
  obtain ⟨v,⟨hf,hl⟩,hv⟩ := (Z.onto_small P gen nl).ge mem
  have z := hw h hh y Z.fy Z.ly
  rw [← hv,hw i Z.at_axis v hf hl,Z.axis_zero gen r hr,mul_zero,hg,one_mul] at z
  rw [Z.restrict_eq hh r hr,z.symm,mul_zero]

end
end Length39.Four.Relations.Pole

#print axioms Length39.Four.Relations.Pole.left_fixed

