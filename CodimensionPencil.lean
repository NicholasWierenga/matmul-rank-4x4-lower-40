module

public import SixRequired

@[expose] public section

/-! Adapted from the separate Rect334 formalization in RectPencil.lean,
which generalized the eigenvalue and determinant arguments in the
preceding defect package. A rectangular analogue of the nonsingular-bilinear pencil bound.
The observability argument generalizes the four-row proofs in IteratedRows,
InvariantRows and DeterminantRoot to arbitrary positive dimension. -/
namespace High39.Pencil
open MMRank Matrix Module Polynomial
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}
abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

section
variable {R : Type*} [CommRing R]
def stepRow (M : Sq r R) (f : Vec r R) : ℕ → Vec r R
  | 0 => f
  | n+1 => stepRow M f n ᵥ* M

def rows (M : Sq r R) (f : Vec r R) : Sq r R :=
  Matrix.of fun i => stepRow M f i.val

theorem row_map {S : Type*} [CommRing S] (φ : R →+* S) (M : Sq r R) (f : Vec r R) (n : ℕ) (j : Fin r) :
    φ (stepRow M f n j) = stepRow (M.map φ) (φ ∘ f) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [stepRow,stepRow,vecMul,vecMul,dotProduct,dotProduct,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,ih]
    rfl

end

section
variable (T : End K (Vec r K)) (f : Vec r K)

def survive (n : ℕ) : Submodule K (Vec r K) where
  carrier := {x | ∀ k : ℕ, k < n → stepRow T.toMatrix' f k ⬝ᵥ x = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := by
    intro x y hx hy k hk
    rw [dotProduct_add,hx k hk,hy k hk,add_zero]
  smul_mem' := by
    intro c x hx k hk
    rw [dotProduct_smul,hx k hk,smul_zero]

theorem survives [IsAlgClosed K] (n : ℕ) (ne : survive T f (n+1) ≠ ⊥)
    (eq : survive T f (n+1) = survive T f n) :
    ∃ u : Vec r K, u ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∃ c : K, T u = c • u := by
  let W := survive T f (n+1)
  have stable (x : W) : T x.val ∈ W := by
    apply eq.ge
    intro k hk
    have h : stepRow T.toMatrix' f (k+1) ⬝ᵥ x.val = 0 :=
      x.property (k+1) (Nat.succ_lt_succ hk)
    rwa [stepRow,← dotProduct_mulVec,LinearMap.toMatrix'_mulVec] at h
  let F : End K W := (T.domRestrict W).codRestrict W stable
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  exact ⟨x.val,fun h => hx.2 (Subtype.ext h),x.property 0 (Nat.zero_lt_succ _),
    c,congrArg Subtype.val hx.apply_eq_smul⟩

theorem eigen_on_hyperplane [IsAlgClosed K] (bad : (rows T.toMatrix' f).det = 0) :
    ∃ u : Vec r K, u ≠ 0 ∧ f ⬝ᵥ u = 0 ∧ ∃ c : K, T u = c • u := by
  by_contra no
  have dim (n : ℕ) : finrank K (survive T f n) ≤ r-n := by
    induction n with
    | zero =>
      exact (survive T f 0).finrank_le.trans_eq (by simp [Vec])
    | succ n ih =>
      by_cases ne : survive T f (n+1) = ⊥
      · rw [ne,finrank_bot];omega
      have sub : survive T f (n+1) ≤ survive T f n :=
        fun _ h k hk => h k (Nat.lt_succ_of_lt hk)
      have strict := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne sub (fun e => no (survives T f n ne e)))
      omega
  have zero : survive T f r = ⊥ := Submodule.finrank_eq_zero.mp
    (by have := dim r; omega)
  have inj : Function.Injective (rows T.toMatrix' f).mulVec := by
    intro x y e
    have mem : x-y ∈ survive T f r := by
      intro k hk
      have eq : (rows T.toMatrix' f) *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
      exact congrFun eq (⟨k,hk⟩ : Fin r)
    rw [zero] at mem
    exact sub_eq_zero.mp mem
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero bad

end

variable {A : Type*} [AddCommGroup A] [Module K A]

def mark (T : A →ₗ[K] End K (Vec r K)) (L : A →ₗ[K] Vec r K) (f : A) := (rows (T f).toMatrix' (L f)).det

theorem mark_poly (T : A →ₗ[K] End K (Vec r K)) (L : A →ₗ[K] Vec r K) (f g : A) :
    ∃ p : K[X], ∀ t : K, p.eval t = mark T L (f+t • g) := by
  let M : Sq r (K[X]) := Matrix.of fun i j =>
    Polynomial.C ((T f).toMatrix' i j) + X * Polynomial.C ((T g).toMatrix' i j)
  let v : Vec r (K[X]) := fun i => Polynomial.C (L f i) + X * Polynomial.C (L g i)
  refine ⟨(rows M v).det,?_⟩
  intro t
  let φ := evalRingHom t
  have fm : M.map φ = (T (f+t • g)).toMatrix' := by
    ext i j
    change Polynomial.eval t (M i j) = _
    simp [M,LinearMap.toMatrix'_apply]
    exact mul_comm _ _
  have fv : φ ∘ v = L (f+t • g) := by
    funext i
    change Polynomial.eval t (v i) = _
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    dsimp only [v]
    rw [eval_add,eval_mul,eval_X,eval_C,eval_C]
  change φ (rows M v).det = _
  rw [RingHom.map_det,mark]
  apply congrArg Matrix.det
  ext i j
  exact (row_map φ M v i.val j).trans (by rw [fm,fv];rfl)

theorem constant_poly [IsAlgClosed K] (p : K[X]) (h : ∀ t : K, p.eval t ≠ 0) :
    ∀ t : K, p.eval t = p.eval 0 := by
  have e : p.natDegree = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (fun e => hn (by rw [natDegree,e];rfl))
    exact h x hx
  intro t
  rw [eq_C_of_natDegree_eq_zero e,eval_C,eval_C]

variable [NeZero r]

theorem mark_zero (T : A →ₗ[K] End K (Vec r K)) (L : A →ₗ[K] Vec r K) : mark T L 0 = 0 := by
  have z (n : ℕ) : stepRow (T 0).toMatrix' 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stepRow,ih,zero_vecMul]
  have e : rows (T 0).toMatrix' 0 = 0 := by
    ext i j
    exact congrFun (z i.val) j
  rw [mark,map_zero L,e,det_zero]

variable [FiniteDimensional K A]

theorem mark_root [IsAlgClosed K] (P : Submodule K A) (dp : 2 ≤ finrank K P)
    (T : A →ₗ[K] End K (Vec r K)) (L : A →ₗ[K] Vec r K) : ∃ f ∈ P, f ≠ 0 ∧ mark T L f = 0 := by
  by_contra! bad
  have pn : P ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨g,hg,gn⟩ := P.ne_bot_iff.mp pn
  have ex : ¬ P ≤ Submodule.span K {g} := by
    intro le
    have d := Submodule.finrank_mono le
    rw [finrank_span_singleton gn] at d
    omega
  obtain ⟨f,hf,fn⟩ := Set.not_subset.mp ex
  have along (x y : A) (hx : x ∈ P) (hy : y ∈ P) (ind : ∀ t : K, x+t • y ≠ 0)
      (t : K) : mark T L (x+t • y) = mark T L x := by
    obtain ⟨p,hp⟩ := mark_poly T L x y
    have all (s : K) : p.eval s ≠ 0 := by
      rw [hp]
      exact bad _ (P.add_mem hx (P.smul_mem _ hy)) (ind s)
    simpa only [hp,zero_smul,add_zero] using constant_poly p all t
  have many (c : K) (cn : c ≠ 0) : mark T L (c • f) = mark T L g := by
    have act : c • f ∉ Submodule.span K {g} := fun h =>
      fn ((Submodule.smul_mem_iff _ cn).mp h)
    have a : ∀ t : K, c • f + t • g ≠ 0 := fun t e => act
      (Submodule.mem_span_singleton.mpr ⟨-t,by rw [neg_smul];exact (eq_neg_of_add_eq_zero_left e).symm⟩)
    have b : ∀ t : K, g+t • f ≠ 0 := by
      intro t e
      have tn : t ≠ 0 := fun h => gn (by rwa [h,zero_smul,add_zero] at e)
      exact fn ((Submodule.smul_mem_iff _ tn).mp
        (by rw [eq_neg_of_add_eq_zero_right e];exact Submodule.neg_mem _ (Submodule.subset_span (by simp))))
    have z := along _ _ (P.smul_mem c hf) hg a 1
    rw [one_smul,add_comm] at z
    exact z.symm.trans (along _ _ hg hf b c)
  obtain ⟨p,hp⟩ := mark_poly T L 0 f
  have eq : p = C (mark T L g) := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0 : K)).infinite_compl.mono ?_
    intro t ht
    change eval t p = eval t (C (mark T L g))
    rw [hp,zero_add,eval_C,many t ht]
  have zero := hp 0
  rw [eq,eval_C,zero_smul,add_zero,mark_zero] at zero
  exact bad g hg gn zero


variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- An r-column nonsingular linear space with r+1 rows has dimension at most two. -/
theorem bound [IsAlgClosed K] (hw : finrank K W = r+1)
    (B : A →ₗ[K] Vec r K →ₗ[K] W)
    (hn : ∀ x y, B x y = 0 → x = 0 ∨ y = 0) : finrank K A ≤ 2 := by
  by_contra! high
  let _ : Nontrivial A := finrank_pos_iff.mp (show 0 < finrank K A by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  let U := Submodule.span K {x}
  obtain ⟨P,hP⟩ := U.exists_isCompl
  have dp : 2 ≤ finrank K P := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq U P
    rw [hP.sup_eq_top,hP.inf_eq_bot,finrank_top,finrank_bot,
      show finrank K U = 1 from finrank_span_singleton hx] at e
    omega
  have inj : Function.Injective (B x) := by
    intro a b e
    exact sub_eq_zero.mp ((hn x (a-b) (by rw [map_sub,e,sub_self])).resolve_left hx)
  obtain ⟨R,hR⟩ := (B x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let T : A →ₗ[K] End K (Vec r K) := (R.compRight K).comp B
  have eq : finrank K (W ⧸ (B x).range) = finrank K K := by
    rw [Submodule.finrank_quotient, hw, LinearMap.finrank_range_of_inj inj, finrank_self]
    simp [Vec]
  let φ := LinearEquiv.ofFinrankEq (W ⧸ (B x).range) K eq
  let ℓ := φ.toLinearMap.comp (B x).range.mkQ
  let L : A →ₗ[K] Vec r K := (dotProductEquiv K (Fin r)).symm.toLinearMap.comp
    ((ℓ.compRight K).comp B)
  obtain ⟨a,ha,an,m⟩ := mark_root P dp T L
  obtain ⟨u,un,h0,c,hc⟩ := eigen_on_hyperplane (T a) (L a) m
  have hu : B a u ∈ (B x).range := by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply φ.injective
    rw [map_zero]
    have e : L a ⬝ᵥ u = ℓ (B a u) :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin r)).apply_symm_apply
        (ℓ.comp (B a))) u
    exact e.symm.trans h0
  obtain ⟨v,hv⟩ := hu
  change R (B a u) = c • u at hc
  have ev : v = c • u :=
    (LinearMap.congr_fun hR v).symm.trans ((congrArg R hv).trans hc)
  have vanish : B (a - c • x) u = 0 := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,← map_smul,← ev,hv,sub_self]
  have ee := sub_eq_zero.mp ((hn _ u vanish).resolve_right un)
  exact an (Submodule.disjoint_def.mp hP.disjoint a (Submodule.mem_span_singleton.mpr
    ⟨c,ee.symm⟩) ha)

end
end High39.Pencil

#print axioms High39.Pencil.bound
