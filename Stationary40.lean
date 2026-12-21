module

public import PoleLeft40
public import NoSharedPlane40

@[expose] public section

/-! Three moving rows and their common annihilator. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p : V K} {α : Dual K H} {i : H}

theorem joint_null (p q r : V K) :
    ∃ v : V K, v ≠ 0 ∧ p ⬝ᵥ v = 0 ∧ q ⬝ᵥ v = 0 ∧ r ⬝ᵥ v = 0 := by
  let L := (dotProductBilin K K p).prod ((dotProductBilin K K q).prod (dotProductBilin K K r))
  have ne : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod])
  obtain ⟨v,hv,nv⟩ := (Submodule.ne_bot_iff _).mp ne
  change (p ⬝ᵥ v,q ⬝ᵥ v,r ⬝ᵥ v) = ((0 : K),0,0) at hv
  exact ⟨v,nv,by simpa only [Prod.mk.injEq] using hv⟩

theorem proportional_row {c : V K} (bn : b ≠ 0)
    (van : ∀ v, b ⬝ᵥ v = 0 → c ⬝ᵥ v = 0) : ∃ t : K, c = t • b := by
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one b bn
  rw [dotProduct_comm] at hu
  refine ⟨c ⬝ᵥ u,sub_eq_zero.mp (dotProduct_eq_zero_iff.mp ?_)⟩
  intro w
  have h := van (w - (b ⬝ᵥ w) • u)
    (by rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self])
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_comm] at h
  rwa [sub_dotProduct,smul_dotProduct,smul_eq_mul]

omit [FiniteDimensional K H] in
theorem Physical.third_row (P : Physical T) {c d v : V K}
    (bn : b ≠ 0) (ic : ¬ ∃ t : K, c = t • b) (vn : v ≠ 0)
    (van : ∀ h, b ⬝ᵥ T h v = 0 ∧ c ⬝ᵥ T h v = 0 ∧ d ⬝ᵥ T h v = 0)
    (w : V K) (bw : b ⬝ᵥ w = 0) (cw : c ⬝ᵥ w = 0) : d ⬝ᵥ w = 0 := by
  let M : Submodule K (V K) := coordinateHyperplane b ⊓ coordinateHyperplane c
  have lt : M < coordinateHyperplane b := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro le
    exact ic (proportional_row bn (fun u hu => (le hu).2))
  have sm := Submodule.finrank_lt_finrank_of_lt lt
  have hi : finrank K (coordinateHyperplane b) + 1 = 4 := hyper_dim b bn
  have eq : (T.flip v).range = M := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨h,rfl⟩
      exact ⟨(van h).1,(van h).2.1⟩
    exact le_trans (show finrank K M ≤ 2 from (show ∀ m n : ℕ, m < n → n + 1 = 4 → m ≤ 2 by omega) _ _ sm hi) (P.high v vn)
  obtain ⟨h,rfl⟩ := eq.ge (show w ∈ M from ⟨bw,cw⟩)
  exact (van h).2.2

end
end Length39.Four.Relations

/-! The first and second derivatives of a decomposable relation. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p : V K} {α : Dual K H} {i : H}

variable [CharZero K] {δ : Derivation ℚ K K}

omit [FiniteDimensional K H] in
theorem row_diff (eq : ∀ h v, b ⬝ᵥ T h v = α h * (p ⬝ᵥ v)) (h k : H)
    (dh : ∀ v : V K, δ ∘ T h v = T k v + T h (δ ∘ v)) (v : V K) :
    (δ ∘ b) ⬝ᵥ T h v = (δ (α h) - α k) * (p ⬝ᵥ v) + α h * ((δ ∘ p) ⬝ᵥ v) := by
  have e := congrArg δ (eq h v)
  rw [diff_dot,dh,dotProduct_add,eq,eq,Derivation.leibniz,diff_dot,smul_eq_mul,smul_eq_mul] at e
  linear_combination e

theorem row_diff2 (eq : ∀ h v, b ⬝ᵥ T h v = α h * (p ⬝ᵥ v))
    (zero : ∀ c ∈ coefficients T, δ c = 0) (h k : H)
    (dh : ∀ v : V K, δ ∘ T h v = T k v + T h (δ ∘ v)) (v : V K) (hv : p ⬝ᵥ v = 0) :
    (δ ∘ δ ∘ b) ⬝ᵥ T h v =
      2 * (δ (α h) - α k) * ((δ ∘ p) ⬝ᵥ v) + α h * ((δ ∘ δ ∘ p) ⬝ᵥ v) := by
  obtain ⟨j,dj⟩ := motion k zero
  have e := congrArg δ (row_diff eq h k dh v)
  rw [diff_dot,dh,dotProduct_add,row_diff eq k j dj,row_diff eq h k dh,
    map_add,Derivation.leibniz,Derivation.leibniz,diff_dot,diff_dot,hv] at e
  simp only [smul_eq_mul] at e
  linear_combination e

end
end Length39.Four.Relations

/-! A varying left factor forces a common image plane or a common source hyperplane. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p : V K} {α : Dual K H} {i : H}

variable [CharZero K] {δ : Derivation ℚ K K}

theorem Physical.drift (P : Physical T) (bn : b ≠ 0)
    (eq : ∀ h v, b ⬝ᵥ T h v = α h * (p ⬝ᵥ v))
    (zero : ∀ c ∈ coefficients T, δ c = 0)
    (ind : ¬ ∃ t : K, δ ∘ b = t • b)
    (h k : H) (dh : ∀ v : V K, δ ∘ T h v = T k v + T h (δ ∘ v))
    (ha : α h = 0) (ka : α k ≠ 0) (w : V K) (wp : p ⬝ᵥ w = 0) :
    (δ ∘ p) ⬝ᵥ w = 0 := by
  obtain ⟨v,nv,hv,qv,rv⟩ := joint_null p (δ ∘ p) (δ ∘ δ ∘ p)
  have all (a : H) : b ⬝ᵥ T a v = 0 ∧ (δ ∘ b) ⬝ᵥ T a v = 0 ∧
      (δ ∘ δ ∘ b) ⬝ᵥ T a v = 0 := by
    obtain ⟨a',da⟩ := motion a zero
    rw [eq,row_diff eq a a' da,row_diff2 eq zero a a' da v hv,hv,qv,rv]
    simp
  have eb : b ⬝ᵥ T h w = 0 := by rw [eq,wp,mul_zero]
  have ec : (δ ∘ b) ⬝ᵥ T h w = 0 := by rw [row_diff eq h k dh,wp,ha]; simp
  have ed := P.third_row bn ind nv all (T h w) eb ec
  rw [row_diff2 eq zero h k dh w wp,ha,map_zero,zero_sub,zero_mul,add_zero] at ed
  exact (mul_eq_zero.mp ed).resolve_left (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ka))

theorem Physical.fixed_row (P : Physical T) (bn : b ≠ 0)
    (eq : ∀ h v, b ⬝ᵥ T h v = α h * (p ⬝ᵥ v))
    (source : ∀ c : V K, (¬ ∃ t : K, c = t • b) →
        (∀ h v, p ⬝ᵥ v = 0 → b ⬝ᵥ T h v = 0 ∧ c ⬝ᵥ T h v = 0) → False)
    (target : ∀ c : V K, (¬ ∃ t : K, c = t • b) →
        (∀ h v, α h = 0 → b ⬝ᵥ T h v = 0 ∧ c ⬝ᵥ T h v = 0) → False)
    (zero : ∀ c ∈ coefficients T, δ c = 0) :
    ∃ t : K, δ ∘ b = t • b := by
  by_contra ind
  apply target _ ind
  intro h v ha
  obtain ⟨k,dh⟩ := motion h zero
  have ka : α k = 0 := by
    by_contra ka
    apply source _ ind
    intro j u pu
    obtain ⟨r,dr⟩ := motion j zero
    rw [eq,row_diff eq j r dr,pu,P.drift bn eq zero ind h k dh ha ka u pu]
    simp
  rw [eq,row_diff eq h k dh,ha,ka,map_zero]
  simp

end
end Length39.Four.Relations

/-! Promote the relation at a pole to the whole space. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l p : V K} {α : Dual K H} {i : H}

variable [CharZero K] [IsAlgClosed K]

theorem Pole.total (Z : Pole T f y b l α i) (P : Physical T) (gen : Typical T f)
    (nl : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range) :
    ∃ p : V K, (∀ h v, b ⬝ᵥ T h v = α h * (p ⬝ᵥ v)) ∧
      (∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v) := by
  obtain ⟨j,hj⟩ := LinearMap.surjective_of_ne_zero Z.an 1
  obtain ⟨p,hp⟩ := (dotProductEquiv K (Fin 4)).surjective ((dotProductBilin K K b).comp (T j))
  have hp' (v : V K) : p ⬝ᵥ v = b ⬝ᵥ T j v := DFunLike.congr_fun hp v
  refine ⟨p,?_,?_⟩
  · intro h v
    have e := Z.left_fixed P gen nl (h - α h • j)
      (by rw [map_sub,map_smul,smul_eq_mul,hj,mul_one,sub_self]) v
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,dotProduct_sub,
      dotProduct_smul,smul_eq_mul] at e
    rw [hp']
    exact sub_eq_zero.mp e
  · intro v hv
    rw [hp',Z.eq j v hv,hj,one_mul]

variable {I : Type*} [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}

theorem Narrow.stationary [Uncountable K] (A : Narrow a η S) (nl : NoLine a η)
    {α : Dual K (fullMaps a η)} {i : fullMaps a η}
    (Z : Pole (ops a η) f y b l α i) (gen : Typical (ops a η) f) :
    ∃ p : V K, (∀ h v, b ⬝ᵥ ops a η h v = α h * (p ⬝ᵥ v)) ∧
      (∀ v, f ⬝ᵥ v = 0 → p ⬝ᵥ v = l ⬝ᵥ v) ∧
      (∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients (ops a η), δ c = 0) →
        ∀ h k, (∀ v : V K, δ ∘ ops a η h v = ops a η k v + ops a η h (δ ∘ v)) →
          α h = 0 → α k = 0) ∧
      (∀ (δ : Derivation ℚ K K), (∀ c ∈ coefficients (ops a η), δ c = 0) →
        ∃ t : K, δ ∘ p = t • p) := by
  obtain ⟨p,eq,pe⟩ := Z.total A.physical gen nl
  have fixed (δ : Derivation ℚ K K) (zero : ∀ c ∈ coefficients (ops a η), δ c = 0) :
      ∃ t : K, δ ∘ b = t • b :=
    A.physical.fixed_row Z.bn eq
      (fun c => A.physical.no_fixed_plane p b c Z.bn)
      (fun c => A.no_shared nl α b c Z.an Z.bn) zero
  obtain ⟨w,fw,lw⟩ := Z.live
  have pw : p ⬝ᵥ w ≠ 0 := by rwa [pe w fw]
  refine ⟨p,eq,pe,?_,?_⟩
  · intro δ zero h k dh ha
    obtain ⟨t,ht⟩ := fixed δ zero
    have e := row_diff eq h k dh w
    rw [ht,smul_dotProduct,eq,ha,map_zero,zero_sub,zero_mul,zero_mul,add_zero,smul_zero,
      neg_mul,eq_neg_iff_add_eq_zero,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right pw
  · intro δ zero
    obtain ⟨t,ht⟩ := fixed δ zero
    obtain ⟨j,hj⟩ := LinearMap.surjective_of_ne_zero Z.an 1
    obtain ⟨k,dk⟩ := motion j zero
    apply proportional_row (fun hp => pw (by rw [hp,zero_dotProduct]))
    intro v hv
    have e := row_diff eq j k dk v
    rw [ht,smul_dotProduct,eq,hv,hj,mul_zero,mul_zero,zero_add,one_mul,smul_zero] at e
    exact e.symm

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Narrow.stationary
