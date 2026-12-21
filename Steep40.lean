module

public import Pole40

@[expose] public section

/-! Excluding rank three at a pole by differentiating the kernel and the evaluation point. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l : V K} {α : Dual K H} {i : H}

namespace Pole

private theorem cut_bound (U W : Submodule K H) {n : ℕ} (dim : finrank K U ≤ n + 1)
    {x : H} (hx : x ∈ U) (out : x ∉ W) : finrank K (U ⊓ W : Submodule K H) ≤ n :=
  Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge inf_le_left (fun le => out (le hx).2))).trans_le dim)

private theorem multiple (U : Submodule K H) (dim : finrank K U ≤ 1)
    {x w : H} (hx : x ∈ U) (xn : x ≠ 0) (hw : w ∈ U) : ∃ a : K, a • x = w := by
  have same := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (dim.trans_eq (finrank_span_singleton xn).symm)
  exact Submodule.mem_span_singleton.mp (same.ge hw)

omit [FiniteDimensional K H] in
private theorem detect (Z : Pole T f y b l α i) (rank : 3 ≤ finrank K (T i).range)
    (v : V K) (hv : T i v ∈ (T.flip y).range) : f ⬝ᵥ v = 0 := by
  let W := (T.flip y).range.comap (T i)
  have inc : coordinateHyperplane f ≤ W := fun u hu => Z.plane u hu
  have proper : W ≠ ⊤ := by
    intro e
    have sub : (T i).range ≤ (T.flip y).range := by
      rintro _ ⟨w,rfl⟩
      exact show w ∈ W from e.ge trivial
    exact (by decide : ¬ (3:ℕ) ≤ 2) (rank.trans ((Submodule.finrank_mono sub).trans_eq Z.size))
  have sm := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at sm
  have same := Submodule.eq_of_le_of_finrank_le inc
    (Nat.le_of_lt_succ sm |>.trans_eq (show finrank K (coordinateHyperplane f) = 3 from
      Nat.add_right_cancel (hyper_dim _ Z.fn)).symm)
  exact same.ge (show v ∈ W from hv)

omit [FiniteDimensional K H] in
/-- The two rows cut out a plane whose image lies on the kernel of the readout. -/
private theorem common_kernel (Z : Pole T f y b l α i) :
    ∃ z : V K, z ≠ 0 ∧ f ⬝ᵥ z = 0 ∧ l ⬝ᵥ z = 0 ∧ T i z = 0 := by
  let Q := coordinateHyperplane f ⊓ coordinateHyperplane l
  have big : 2 ≤ finrank K Q := by
    let L := dotProductBilin K K l
    have d : finrank K ((coordinateHyperplane f).map L) + finrank K Q = 3 :=
      (count_kernel L _).trans (Nat.add_right_cancel (hyper_dim _ Z.fn))
    have hi := ((coordinateHyperplane f).map L).finrank_le
    rw [Module.finrank_self] at hi
    omega
  obtain ⟨c,read⟩ := Z.read
  obtain ⟨h,hn⟩ := DFunLike.ne_iff.mp Z.an
  have out : T h y ∉ coordinateHyperplane c := fun e => hn ((read h).symm.trans e)
  have small := cut_bound (T.flip y).range (coordinateHyperplane c)
    (n := 1) Z.size.le (show T h y ∈ (T.flip y).range from ⟨h,rfl⟩) out
  have inc : Q.map (T i) ≤ (T.flip y).range ⊓ coordinateHyperplane c := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨k,hk,e⟩ := Z.line v hv.1 hv.2
    rw [e]
    exact ⟨⟨k,rfl⟩,(read k).trans hk⟩
  have pos : 1 ≤ finrank K (Q ⊓ (T i).ker : Submodule K (V K)) := by
    have lo := (Submodule.finrank_mono inc).trans small
    exact (show ∀ a b c : ℕ, a ≤ 1 → 2 ≤ c → a + b = c → 1 ≤ b by omega)
      _ _ _ lo big (count_kernel (T i) Q)
  obtain ⟨z,hz,zn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp pos)
  exact ⟨z,zn,hz.1.1,hz.1.2,hz.2⟩

/-- A direction moving the kernel vector out of the image plane separates both
the operator line and the line through the evaluation point. -/
private theorem separate (Z : Pole T f y b l α i) (P : Physical T)
    (rank : 3 ≤ finrank K (T i).range)
    {z k} (az : T i z = 0) (ak : α k = 0)
    (out : T k z ∉ (T.flip y).range) :
    (∀ h, α h = 0 → T h z ∈ (T.flip y).range → ∃ a : K, a • i = h) ∧
    ∃ j, T j y = 0 ∧ T j z ∉ (T.flip y).range := by
  let E := (T.flip y).range
  have dim : finrank K α.ker ≤ 2 := by
    have lt := Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (mt LinearMap.ker_eq_top.mp Z.an))
    rw [finrank_top,P.dim] at lt
    exact Nat.le_of_lt_succ lt
  have one := cut_bound α.ker (E.comap (T.flip z)) dim (x := k) ak out
  have hi : i ∈ (α.ker ⊓ E.comap (T.flip z) : Submodule K H) :=
    ⟨Z.van y Z.fy Z.ly i rfl,show T i z ∈ E by rw [az];exact E.zero_mem⟩
  have line (h : H) (ah : α h = 0) (hz : T h z ∈ E) : ∃ a : K, a • i = h :=
    multiple _ one hi Z.inn ⟨ah,hz⟩
  refine ⟨line,?_⟩
  have pos : 1 ≤ finrank K (T.flip y).ker := by
    have d := (T.flip y).finrank_range_add_finrank_ker
    rw [P.dim,Z.size] at d
    omega
  obtain ⟨j,hj,jn⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp pos)
  refine ⟨j,hj,?_⟩
  intro h
  obtain ⟨a,ha⟩ := line j (Z.kernel j hj) h
  have an : a ≠ 0 := fun e => jn (ha.symm.trans (by rw [e,zero_smul]))
  have iy : i ∈ (T.flip y).ker := ((T.flip y).ker.smul_mem_iff an).mp (ha.symm ▸ hj)
  have small : finrank K (T i).ker ≤ 1 := by
    have d := (T i).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    omega
  obtain ⟨t,ht⟩ := multiple (T i).ker small (x := y) iy Z.yn (w := z) az
  apply out
  rw [← ht,map_smul]
  exact E.smul_mem t ⟨k,rfl⟩

omit [FiniteDimensional K H] in
private theorem move_zero [CharZero K] {δ : Derivation ℚ K K} {h h' : H} {v : V K}
    (move : ∀ x : V K, δ ∘ T h x = T h' x + T h (δ ∘ x)) (zero : T h v = 0) :
    T h' v + T h (δ ∘ v) = 0 := by
  rw [← move,zero]
  funext j
  exact map_zero δ

private theorem fixed_point [CharZero K] (Z : Pole T f y b l α i)
    {δ : Derivation ℚ K K} (const : ∀ c ∈ coefficients T, δ c = 0)
    {z j} (fz : f ⬝ᵥ z = 0) (lz : l ⬝ᵥ z = 0) (jy : T j y = 0)
    (out : T j z ∉ (T.flip y).range)
    (fy : f ⬝ᵥ (δ ∘ y) = 0) (ly : l ⬝ᵥ (δ ∘ y) = 0) :
    ∃ a : K, a • y = δ ∘ y := by
  let Q := coordinateHyperplane f ⊓ coordinateHyperplane l
  obtain ⟨v,fv,lv⟩ := Z.live
  have two : finrank K Q ≤ 2 := cut_bound (coordinateHyperplane f) (coordinateHyperplane l)
    (Nat.add_right_cancel (hyper_dim _ Z.fn) : finrank K (coordinateHyperplane f) = 3).le
    (x := v) fv lv
  let E := (T.flip y).range
  have one := cut_bound Q (E.comap (T j)) two (x := z) ⟨fz,lz⟩ out
  have hy : y ∈ (Q ⊓ E.comap (T j) : Submodule K (V K)) :=
    ⟨⟨Z.fy,Z.ly⟩,show T j y ∈ E by rw [jy];exact E.zero_mem⟩
  obtain ⟨j',move⟩ := motion j const
  apply multiple _ one hy Z.yn
  refine ⟨⟨fy,ly⟩,?_⟩
  change T j (δ ∘ y) ∈ E
  rw [eq_neg_of_add_eq_zero_right (move_zero move jy)]
  exact E.neg_mem ⟨j',rfl⟩

private theorem last_step [CharZero K] (Z : Pole T f y b l α i)
    (rank : 3 ≤ finrank K (T i).range)
    {δ : Derivation ℚ K K} (const : ∀ c ∈ coefficients T, δ c = 0)
    {i' : H} (move : ∀ x : V K, δ ∘ T i x = T i' x + T i (δ ∘ x))
    (op : ∃ a : K, a • i = i') (pt : ∃ a : K, a • y = δ ∘ y)
    {v : V K} (fv : f ⬝ᵥ v = 0) (nz : (δ ∘ f) ⬝ᵥ v ≠ 0) : False := by
  obtain ⟨h,hh⟩ := Z.plane v fv
  change T h y = T i v at hh
  obtain ⟨h',mh⟩ := motion h const
  obtain ⟨a,ha⟩ := op
  obtain ⟨t,ht⟩ := pt
  let E := (T.flip y).range
  have mem : δ ∘ T i v ∈ E := by
    rw [← hh,mh,← ht,map_smul]
    exact E.add_mem ⟨h',rfl⟩ (E.smul_mem t ⟨h,rfl⟩)
  have sub : T i' v ∈ E := by
    rw [← ha,map_smul,LinearMap.smul_apply]
    exact E.smul_mem a (Z.plane v fv)
  have here : T i (δ ∘ v) ∈ E := by
    have m := E.sub_mem mem sub
    rwa [move,add_sub_cancel_left] at m
  have d := congrArg δ fv
  rw [diff_dot,map_zero,Z.detect rank _ here,add_zero] at d
  exact nz d

/-- The operator at a pole cannot have rank three when the two scalar
directions are preserved by the coefficient-fixing derivations. -/
theorem steep_absurd [CharZero K] [IsAlgClosed K] (Z : Pole T f y b l α i)
    (P : Physical T) (gen : Typical T f) (rank : 3 ≤ finrank K (T i).range)
    (p : V K) (eq : ∀ h v, b ⬝ᵥ T h v = α h * (p ⬝ᵥ v))
    (pe : ∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v)
    (ag : ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) →
      ∀ h h', (∀ v : V K, δ ∘ T h v = T h' v + T h (δ ∘ v)) → α h = 0 → α h' = 0)
    (pg : ∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients T, δ c = 0) →
      ∃ t : K, δ ∘ p = t • p) : False := by
  obtain ⟨z,zn,fz,lz,az⟩ := Z.common_kernel
  have ai := Z.van y Z.fy Z.ly i rfl
  -- Move the hyperplane transversely to z.
  obtain ⟨g,hg⟩ := not_forall.mp (mt dotProduct_eq_zero_iff.mp zn)
  obtain ⟨D,dc,dg⟩ := gen.free g
  obtain ⟨k,mk⟩ := motion i dc
  have out : T k z ∉ (T.flip y).range := by
    intro h
    have mem : T i (D ∘ z) ∈ (T.flip y).range := by
      rw [eq_neg_of_add_eq_zero_right (move_zero mk az)]
      exact Submodule.neg_mem _ h
    have d := congrArg D fz
    rw [diff_dot,map_zero,Z.detect rank _ mem,add_zero,show D ∘ f = g from funext dg,
      dotProduct_comm] at d
    exact hg d
  obtain ⟨line,j,jy,jz⟩ := Z.separate P rank az (ag D dc i k mk ai) out
  -- Moving in direction p now fixes the two distinguished lines.
  obtain ⟨δ,const,df⟩ := gen.free p
  have dp : δ ∘ f = p := funext df
  have tangent (u : V K) (fu : f ⬝ᵥ u = 0) (lu : l ⬝ᵥ u = 0) :
      f ⬝ᵥ (δ ∘ u) = 0 := by
    have d := congrArg δ fu
    rwa [diff_dot,map_zero,dp,pe u fu,lu,zero_add] at d
  obtain ⟨i',mi⟩ := motion i const
  have iz : T i' z ∈ (T.flip y).range := by
    rw [eq_neg_of_add_eq_zero_left (move_zero mi az)]
    exact Submodule.neg_mem _ (Z.plane _ (tangent z fz lz))
  have op := line i' (ag δ const i i' mi ai) iz
  have fy := tangent y Z.fy Z.ly
  have ly : l ⬝ᵥ (δ ∘ y) = 0 := by
    obtain ⟨t,ht⟩ := pg δ const
    have py : p ⬝ᵥ y = 0 := by
      obtain ⟨h,hn⟩ := DFunLike.ne_iff.mp Z.an
      apply mul_left_cancel₀ (show α h ≠ 0 from hn)
      rw [← eq,Z.eq _ _ Z.fy,Z.ly]
    have d := congrArg δ py
    rwa [diff_dot,map_zero,ht,smul_dotProduct,py,smul_zero,zero_add,pe _ fy] at d
  have pt := Z.fixed_point const fz lz jy jz fy ly
  obtain ⟨v,fv,lv⟩ := Z.live
  exact Z.last_step rank const mi op pt fv (by rw [dp,pe _ fv];exact lv)

end Pole
end
end Length39.Four.Relations
