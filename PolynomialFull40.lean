module

public import Refined40
public import PolynomialModel40

@[expose] public section

/-! Minimum growth under a product without zero divisors makes both
factors, and their product, interpolation codes after deleting repeated
directions. Shortening either factor preserves separation on the other
factor. -/
namespace Length39.Small
open Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M N : Submodule K (I → K)} {S : Set I}

structure MinProduct (M N : Submodule K (I → K)) : Prop where
  left : 2 ≤ finrank K M
  right : 2 ≤ finrank K N
  tight : finrank K (M*N) + 1 = finrank K M + finrank K N
  nz : ∀ m ∈ M, ∀ n ∈ N, m*n = 0 → m = 0 ∨ n = 0

def separates (M : Submodule K (I → K)) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ m ∈ M, m i ≠ 0 ∧ m j = 0

def interpolates (M : Submodule K (I → K)) (S : Set I) : Prop :=
  ∀ i ∈ S, ∀ G : Set I, G ⊆ S → i ∉ G → G.ncard < finrank K M →
    ∃ m ∈ M, m i ≠ 0 ∧ ∀ j ∈ G, m j = 0

namespace MinProduct
variable (P : MinProduct M N)
include P

omit [Fintype I] in
theorem swap : MinProduct N M := by
  refine ⟨P.right,P.left,?_,?_⟩
  · rw [mul_comm,add_comm (finrank K N),P.tight]
  intro n hn m hm h
  exact (P.nz _ hm _ hn ((mul_comm _ _).trans h)).symm

theorem shorten_left (i : I) (mi : active M i) (ni : active N i) :
    cut M i * N = cut (M*N) i ∧
    finrank K (cut M i * N) + 1 = finrank K (cut M i) + finrank K N := by
  obtain ⟨m,hm,mn⟩ := mi
  obtain ⟨y,hy,yn⟩ := ni
  have dc := dim_cut M i ⟨m,hm,mn⟩
  have ec := dim_cut (M*N) i ⟨_,Submodule.mul_mem_mul hm hy,mul_ne_zero mn yn⟩
  have sub : cut M i * N ≤ cut (M*N) i := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨hx',hz⟩ := (mem_cut M i x).mp hx
    exact (mem_cut _ _ _).mpr ⟨Submodule.mul_mem_mul hx' hy,by rw [Pi.mul_apply,hz,zero_mul]⟩
  have l := P.left
  have r := P.right
  have t := P.tight
  have gr := coordinate_product_growth_of_noZeroDivisors (cut M i) N
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (fun x hx => P.nz x ((mem_cut _ _ _).mp hx).1)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact ⟨eq,by rw [eq];omega⟩

theorem separate_right (ma : ∀ i ∈ S, active M i) (na : ∀ i ∈ S, active N i)
    (sep : separates M S) : separates N S := by
  intro i hi j hj ij
  obtain ⟨m,hm,mn,mz⟩ := sep _ hi _ hj ij
  obtain ⟨y,hy,yn⟩ := na i hi
  have pass := (P.swap.shorten_left j (na j hj) (ma j hj)).1
  have live : active (cut N j * M) i := by
    rw [pass]
    exact ⟨y*m,(mem_cut _ _ _).mpr ⟨Submodule.mul_mem_mul hy hm,
      by rw [Pi.mul_apply,mz,mul_zero]⟩,mul_ne_zero yn mn⟩
  by_contra! bad
  have sub : cut N j * M ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro x hx y _
    obtain ⟨h,hz⟩ := (mem_cut _ _ _).mp hx
    have e : x i = 0 := by_contra fun n => bad x h n hz
    change x i * y i = 0
    rw [e,zero_mul]
  obtain ⟨x,hx,xn⟩ := live
  exact xn (sub hx)

theorem interpolate_left (ma : ∀ i ∈ S, active M i) (na : ∀ i ∈ S, active N i)
    (sep : separates M S) : interpolates M S := by
  classical
  intro i hi G sub out small
  generalize kdef : G.ncard = k
  induction k using Nat.strong_induction_on generalizing M S G with
  | h k ih =>
    rcases G.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · obtain ⟨m,hm,mn⟩ := ma i hi
      exact ⟨m,hm,mn,by simp⟩
    have js := sub hj
    have ij : i ≠ j := fun e => out (e.symm ▸ hj)
    let T := S \ {j}
    let F := G \ {j}
    have it : i ∈ T := ⟨hi,ij⟩
    have fsub : F ⊆ T := fun _ h => ⟨sub h.1,h.2⟩
    have less : F.ncard < k := by
      rw [← kdef]
      exact Set.ncard_lt_ncard (show F ⊂ G from ⟨fun _ h => h.1,fun h => (h hj).2 rfl⟩)
    by_cases empty : F = ∅
    · obtain ⟨m,hm,mn,mz⟩ := sep _ hi _ js ij
      refine ⟨m,hm,mn,?_⟩
      intro x hx
      by_cases eq : x = j
      · rwa [eq]
      have mem : x ∈ F := ⟨hx,eq⟩
      rw [empty] at mem
      exact mem.elim
    have pos : 1 ≤ F.ncard := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_iff_ne_empty.mpr empty)
    have dc := dim_cut M j (ma j js)
    have cutP : MinProduct (cut M j) N :=
      ⟨by omega,P.right,(P.shorten_left _ (ma _ js) (na _ js)).2,
        fun x hx => P.nz x ((mem_cut _ _ _).mp hx).1⟩
    have live (x : I) (hx : x ∈ T) : active (cut M j) x := by
      obtain ⟨m,hm,mn,mz⟩ := sep _ hx.1 _ js hx.2
      exact ⟨m,(mem_cut _ _ _).mpr ⟨hm,mz⟩,mn⟩
    have activeN (x : I) (hx : x ∈ T) : active N x := na x hx.1
    have sepN : separates N T :=
      fun _ hx _ hy => P.separate_right ma na sep _ hx.1 _ hy.1
    have sep' := cutP.swap.separate_right activeN live sepN
    obtain ⟨m,hm,mn,mz⟩ := ih _ less cutP live activeN sep' it F fsub
      (fun h => out h.1) (by omega) rfl
    obtain ⟨hm',mj⟩ := (mem_cut _ _ _).mp hm
    refine ⟨m,hm',mn,?_⟩
    intro x hx
    by_cases e : x = j
    · rwa [e]
    exact mz _ ⟨hx,e⟩

theorem interpolate (ma : ∀ i ∈ S, active M i) (na : ∀ i ∈ S, active N i)
    (sep : separates M S) : interpolates (M*N) S := by
  classical
  intro i hi G sub out small
  have t := P.tight
  have l := P.left
  have r := P.right
  let k := min G.ncard (finrank K M - 1)
  obtain ⟨F,hF,df⟩ := Set.exists_subset_card_eq (show k ≤ G.ncard from min_le_left _ _)
  have fsmall : F.ncard < finrank K M := by unfold k at df;omega
  have gsmall : (G \ F).ncard < finrank K N := by
    rw [Set.ncard_sdiff hF]
    unfold k at df
    omega
  obtain ⟨x,hx,xn,xz⟩ := P.interpolate_left ma na sep _ hi F (hF.trans sub)
    (fun h => out (hF h)) fsmall
  obtain ⟨y,hy,yn,yz⟩ := P.swap.interpolate_left na ma (P.separate_right ma na sep)
    _ hi (G \ F) (fun _ h => sub h.1) (fun h => out h.1) gsmall
  refine ⟨_,Submodule.mul_mem_mul hx hy,mul_ne_zero xn yn,?_⟩
  intro j hj
  by_cases h : j ∈ F
  · rw [Pi.mul_apply,xz _ h,zero_mul]
  rw [Pi.mul_apply,yz _ ⟨hj,h⟩,mul_zero]

end MinProduct
end
end Length39.Small

#print axioms Length39.Small.MinProduct.interpolate



/-! Puncture to two more coordinates than the dimension of the product.
The orthogonal code is a two-space, with at most one zero in each
nonzero word. -/
namespace Length39.Small
open Module MMRank Projection44
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {M N : Submodule K (I → K)} {S : Set I}

def evSet (K : Type*) [Field K] (S : Set I) : (I → K) →ₗ[K] (S → K) where
  toFun x i := x i.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev punctured (M : Submodule K (I → K)) (S : Set I) := M.map (evSet K S)

theorem interpolates.onto (h : interpolates M S) (F : Set I) (sub : F ⊆ S)
    (size : F.ncard ≤ finrank K M) : punctured M F = ⊤ := by
  classical
  have axis (i : F) : Pi.single i (1 : K) ∈ punctured M F := by
    let G := F \ {i.val}
    have small : G.ncard < F.ncard :=
      Set.ncard_lt_ncard ⟨fun _ h => h.1,fun hh => (hh i.property).2 rfl⟩
    obtain ⟨x,hx,xn,xz⟩ := h i.val (sub i.property) G (fun _ hx => sub hx.1)
      (fun he => he.2 rfl) (small.trans_le size)
    refine ⟨(x i.val)⁻¹ • x,M.smul_mem _ hx,?_⟩
    funext j
    change (x i.val)⁻¹ * x j.val = (Pi.single i 1 : F → K) j
    by_cases e : j = i
    · subst j;rw [Pi.single_eq_same,inv_mul_cancel₀ xn]
    rw [Pi.single_eq_of_ne e,xz _ ⟨j.property,fun h => e (Subtype.ext h)⟩,mul_zero]
  apply top_unique
  intro y _
  have eq : y = ∑ i, y i • Pi.single i (1 : K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (axis i))

theorem interpolates.inj (h : interpolates M S) (F : Set I) (sub : F ⊆ S)
    (size : finrank K M ≤ F.ncard) :
    Function.Injective ((evSet K F).domRestrict M) := by
  classical
  obtain ⟨G,gs,dg⟩ := Set.exists_subset_card_eq size
  have top := h.onto G (gs.trans sub) dg.le
  have inj : Function.Injective ((evSet K G).domRestrict M) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,dg])).mpr
      (LinearMap.range_eq_top.mp ((LinearMap.range_domRestrict _ _).trans top))
  intro x y e
  apply inj
  funext i
  exact congrFun e ⟨i.val,gs i.property⟩

theorem interpolates.dim (h : interpolates M S) (size : finrank K M ≤ S.ncard) :
    finrank K (punctured M S) = finrank K M := by
  rw [punctured,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (h.inj S le_rfl size)]

theorem dual_separates (h : interpolates M S) (size : S.ncard = finrank K M + 2)
    (v : S → K) (hv : v ∈ coordinateOrthogonal (punctured M S))
    (i j : S) (ij : i ≠ j) (vi : v i = 0) (vj : v j = 0) : v = 0 := by
  classical
  funext k
  by_cases ki : k = i
  · rwa [ki]
  by_cases kj : k = j
  · rwa [kj]
  let T := ({i,j,k} : Set S)
  let G := Subtype.val '' (Tᶜ : Set S)
  have small : G.ncard < finrank K M := by
    have count := T.ncard_add_ncard_compl
    have dt : T.ncard = 3 := by
      unfold T
      rw [Set.ncard_insert_of_notMem (by simp [ij,Ne.symm ki]),Set.ncard_pair (Ne.symm kj)]
    rw [dt,Nat.card_eq_fintype_card,Set.fintypeCard_eq_ncard] at count
    unfold G
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    omega
  have sub : G ⊆ S := by rintro _ ⟨z,_,rfl⟩;exact z.property
  have out : k.val ∉ G := by
    rintro ⟨x,hx,e⟩
    have xk : x = k := Subtype.ext e
    exact hx (by simp [T,xk])
  obtain ⟨x,hx,xn,xz⟩ := h _ k.property G sub out small
  have e : ∑ l : S, x l.val * v l = 0 := hv _ (Submodule.mem_map_of_mem hx)
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)] at e
  · exact (mul_eq_zero.mp e).resolve_left xn
  intro l _ lk
  by_cases li : l = i
  · rw [li,vi,mul_zero]
  by_cases lj : l = j
  · rw [lj,vj,mul_zero]
  rw [xz _ ⟨l,by simp [T,li,lj,lk],rfl⟩,zero_mul]

def pairSeparated (P : Submodule K (I → K)) : Prop :=
  ∀ v ∈ P, ∀ i j : I, i ≠ j → v i = 0 → v j = 0 → v = 0

theorem puncture_nz (h : interpolates M S) (size : finrank K M < S.ncard)
    (P : Submodule K (S → K)) (hp : pairSeparated P) :
    ∀ x ∈ punctured M S, ∀ v ∈ P, x*v = 0 → x = 0 ∨ v = 0 := by
  classical
  rintro _ ⟨x,hx,rfl⟩ v hv e
  by_cases vn : v = 0
  · exact Or.inr vn
  left
  let G := Subtype.val '' {i : S | v i ≠ 0}
  have sub : G ⊆ S := by rintro _ ⟨z,_,rfl⟩;exact z.property
  have big : finrank K M ≤ G.ncard := by
    let T := {i : S | v i ≠ 0}
    have two : (Tᶜ : Set S).ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite _)).mpr
      intro i hi j hj
      by_contra ij
      exact vn (hp v hv i j ij (not_not.mp hi) (not_not.mp hj))
    have d := T.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card,Set.fintypeCard_eq_ncard] at d
    change finrank K M ≤ (Subtype.val '' T).ncard
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    omega
  have zero : (⟨x,hx⟩ : M) = 0 := by
    apply h.inj G sub big
    rw [map_zero]
    funext i
    obtain ⟨j,hj,eq⟩ := i.property
    change x i.val = 0
    rw [← eq]
    exact (mul_eq_zero.mp (show x j.val * v j = 0 from congrFun e j)).resolve_right hj
  rw [show x = 0 from congrArg Subtype.val zero,map_zero]

omit [Fintype I] in
theorem puncture_mul (M N : Submodule K (I → K)) (S : Set I) :
    punctured M S * punctured N S = punctured (M*N) S := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,rfl⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  intro x hx y hy
  exact Submodule.mul_mem_mul (show evSet K S x ∈ punctured M S from ⟨x,hx,rfl⟩)
    (show evSet K S y ∈ punctured N S from ⟨y,hy,rfl⟩)

structure DualPencil (M N P : Submodule K (I → K)) : Prop where
  dim : finrank K P = 2
  sep : pairSeparated P
  first : MinProduct M P
  second : MinProduct N P

theorem dual_pencil (prod : MinProduct M N)
    (ma : ∀ i ∈ S, active M i) (na : ∀ i ∈ S, active N i)
    (sep : separates M S) (size : S.ncard = finrank K (M*N) + 2) :
    DualPencil (punctured M S) (punctured N S) (coordinateOrthogonal (punctured (M*N) S)) := by
  classical
  let X := punctured M S
  let Y := punctured N S
  let E := punctured (M*N) S
  let P := coordinateOrthogonal E
  have h := prod.interpolate ma na sep
  have l := prod.interpolate_left ma na sep
  have r := prod.swap.interpolate_left na ma (prod.separate_right ma na sep)
  obtain ⟨m2,n2,t,_⟩ := prod
  have dp : finrank K P = 2 := by
    unfold P E
    rw [finrank_coordinateOrthogonal,Set.fintypeCard_eq_ncard,h.dim (by omega)]
    omega
  have dx : finrank K X = finrank K M := l.dim (by omega)
  have dy : finrank K Y = finrank K N := r.dim (by omega)
  have sp : pairSeparated P := dual_separates h size
  have nz := puncture_nz l (by omega) P sp
  have nz' := puncture_nz r (by omega) P sp
  have cost (A B : Submodule K (S → K)) (d : 2 ≤ finrank K A)
      (n : ∀ x ∈ A, ∀ y ∈ P, x*y = 0 → x = 0 ∨ y = 0)
      (add : finrank K A + finrank K B = finrank K (M*N) + 1)
      (eq : A*B = E) : MinProduct A P := by
    have inc : A * P ≤ coordinateOrthogonal B :=
      (le_coordinateOrthogonal_mul_iff _ _ _).mp (by rw [eq])
    have hi := Submodule.finrank_mono inc
    rw [finrank_coordinateOrthogonal,Set.fintypeCard_eq_ncard] at hi
    have low := coordinate_product_growth_of_noZeroDivisors A P
      (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) n
    exact ⟨d,dp.ge,by omega,n⟩
  have eq : X*Y = E := puncture_mul _ _ _
  exact ⟨dp,sp,cost X Y (by omega) nz (by omega) eq,
    cost Y X (by omega) nz' (by omega) ((mul_comm _ _).trans eq)⟩

end
end Length39.Small

#print axioms Length39.Small.dual_pencil




/-! A partial shift with a codimension-one domain produces a cyclic
sequence, provided it has no eigenvector in its domain. -/
namespace Length39.Small.Strings
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

def orbit (T : Module.End K X) (x : X) (n : ℕ) :=
  Submodule.span K ((fun j : ℕ => (T ^ j) x) '' Set.Iio n)

omit [FiniteDimensional K X] in
theorem in_orbit (T : Module.End K X) (x : X) {j n : ℕ} (h : j < n) :
    (T ^ j) x ∈ orbit T x n := Submodule.subset_span ⟨j,h,rfl⟩

theorem orbit_full [IsAlgClosed K] {k : ℕ} (T : Module.End K X) (x : X) (xn : x ≠ 0)
    (dim : finrank K X = k)
    (G : Submodule K X) (live : ∀ j : ℕ, j < (k-1) → (T ^ j) x ∈ G)
    (none : ∀ v ∈ G, v ≠ 0 → ∀ c : K, T v ≠ c • v) :
    orbit T x k = ⊤ := by
  have step (n : ℕ) (hn : n < k) : orbit T x n < orbit T x (n+1) := by
    have le : orbit T x n ≤ orbit T x (n+1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact in_orbit _ _ (Nat.lt_succ_of_lt hj)
    apply lt_of_le_of_ne le
    intro eq
    have mem : x ∈ orbit T x n := by
      rw [eq]
      simpa using in_orbit T x (Nat.zero_lt_succ n)
    let S := orbit T x n
    have sub : S ≤ G := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact live j (lt_of_lt_of_le (show j < n from hj) (by omega))
    have into : S ≤ S.comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change T ((T ^ j) x) ∈ S
      have h := in_orbit T x (Nat.succ_lt_succ (show j < n from hj))
      rw [← eq,pow_succ',Module.End.mul_apply] at h
      exact h
    let F : Module.End K S := (T.domRestrict S).codRestrict S (fun v => into v.property)
    let _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
      (S.ne_bot_iff.mpr ⟨x,mem,xn⟩)
    obtain ⟨c,hc⟩ := F.exists_eigenvalue
    obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
    exact none _ (sub v.property) (fun h => hv.2 (Subtype.ext h)) c
      (congrArg Subtype.val hv.apply_eq_smul)
  have low (n : ℕ) (hn : n ≤ k) : n ≤ finrank K (orbit T x n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have h := Submodule.finrank_lt_finrank_of_lt (step n hn)
      exact Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hn)) h
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (dim.le.trans (low k le_rfl))

theorem chain [IsAlgClosed K] {k : ℕ} (pos : 0 < k) (L R : X →ₗ[K] Y)
    (size : finrank K X = k) (dy : finrank K Y = k+1)
    (li : Function.Injective L) (nz : ∀ v : X, v ≠ 0 → ∀ c : K, R v ≠ c • L v) :
    ∃ r : ℕ → X, Submodule.span K (r '' Set.Iio k) = ⊤ ∧
      ∀ j, j < (k-1) → L (r (j+1)) = R (r j) := by
  let T : Module.End K X := L.leftInverse.comp R
  let q := L.range.mkQ.comp R
  let w : X →ₗ[K] Fin (k-1) → (Y ⧸ L.range) := LinearMap.pi (fun j => q.comp (T ^ j.val))
  have d : finrank K (Y ⧸ L.range) = 1 := by
    rw [Submodule.finrank_quotient,LinearMap.finrank_range_of_inj li,dy,size]
    omega
  have small : finrank K (Fin (k-1) → (Y ⧸ L.range)) < finrank K X := by
    rw [Module.finrank_pi_fintype]
    simp [d,size]
    omega
  obtain ⟨x,hx,xn⟩ := w.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt small)
  have eq (v : X) (hv : v ∈ q.ker) : L (T v) = R v := by
    have mem : R v ∈ L.range := (Submodule.Quotient.mk_eq_zero _).mp (show L.range.mkQ (R v) = 0 from hv)
    obtain ⟨y,hy⟩ := mem
    change L (L.leftInverse (R v)) = R v
    rw [← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr li)]
  have good (j : ℕ) (hj : j < (k-1)) : (T ^ j) x ∈ q.ker :=
    congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
  refine ⟨fun j => (T ^ j) x,orbit_full T x xn size q.ker good ?_,?_⟩
  · intro v hv vn c h
    exact nz v vn c (by rw [← eq v hv,h,map_smul])
  intro j hj
  dsimp only
  rw [pow_succ',Module.End.mul_apply]
  exact eq _ (good j hj)

end
end Length39.Small.Strings

#print axioms Length39.Small.Strings.chain




/-! Polynomial coordinates for two minimum-growth codes with a common
two-dimensional partner. -/
namespace Length39.Small.Strings
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

abbrev evaluated (t w : I → K) (d : ℕ) :=
  (degreeLT K d).map (Rank39.values t w)

omit [Fintype I] in
theorem polynomial_codes (M : Submodule K (I → K)) (k : ℕ) (d : finrank K M = k)
    (t w : I → K) (inc : M ≤ evaluated t w k) :
    M = evaluated t w k := by
  apply Submodule.eq_of_le_of_finrank_le inc
  exact (Submodule.finrank_map_le _ _).trans_eq ((Rank39.polynomial_dim k).trans d.symm)

variable {M N P : Submodule K (I → K)}

def byWord (p : P) : M →ₗ[K] (M*P) :=
  ((LinearMap.mulRight K p.val).domRestrict M).codRestrict (M*P)
    (fun x => Submodule.mul_mem_mul x.property p.property)

theorem string_code [IsAlgClosed K] (h : MinProduct M P) (dp : finrank K P = 2)
    (u v : P) (un : ∀ i, u.val i ≠ 0) (vn : v ∉ Submodule.span K {u})
    (k : ℕ) (dk : finrank K M = k) :
    ∃ w : I → K, M = evaluated (v.val/u.val) w k := by
  have inj : Function.Injective (byWord (M:=M) u) := by
    intro x y e
    apply Subtype.ext
    funext i
    exact mul_right_cancel₀ (un i) (congrFun (congrArg Subtype.val e) i)
  have nz (x : M) (xn : x ≠ 0) (c : K) : byWord v x ≠ c • byWord u x := by
    intro e
    have id : x.val * v.val = c • (x.val*u.val) := congrArg Subtype.val e
    have zero : x.val * (v.val - c • u.val) = 0 := by
      rw [mul_sub,mul_smul_comm,id,sub_self]
    have he := (h.nz _ x.property _ (P.sub_mem v.property (P.smul_mem _ u.property))
      zero).resolve_left (fun e => xn (Subtype.ext e))
    exact vn (Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext (sub_eq_zero.mp he).symm⟩)
  have size := h.tight
  have left := h.left
  have eq : finrank K (M*P) = k+1 := by omega
  obtain ⟨r,span,step⟩ := chain (by omega : 0 < k) _ _ dk eq inj nz
  let t := v.val / u.val
  have val (j : ℕ) (hj : j < k) (i : I) : (r j).val i = (r 0).val i * t i ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (r (j+1)).val i * u.val i = (r j).val i * v.val i :=
        congrFun (congrArg Subtype.val (step j (by omega))) i
      apply mul_right_cancel₀ (un i)
      rw [e,ih (by omega),pow_succ,← mul_assoc, mul_assoc _ (t i) (u.val i)]
      rw [show t i = v.val i / u.val i from rfl,div_mul_cancel₀ _ (un i)]
  refine ⟨(r 0).val, polynomial_codes M k dk t _ ?_⟩
  have he := congrArg (Submodule.map M.subtype) span
  rw [Submodule.map_span,Set.image_image,Submodule.map_top,Submodule.range_subtype] at he
  conv_lhs => rw [← he]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  refine ⟨X^j,Rank39.polynomial_mem (by rw [natDegree_X_pow];exact hj),?_⟩
  funext i
  change (r 0).val i * eval (t i) (X^j) = (r j).val i
  rw [eval_pow,eval_X,val j hj]

omit [Fintype I] in
theorem product_code (t w z : I → K) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    evaluated t w m * evaluated t z n ≤ evaluated t (w*z) (m+n-1) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  refine ⟨p*q,Rank39.polynomial_mem ?_,?_⟩
  · have x := Rank39.polynomial_lt hm hp
    have y := Rank39.polynomial_lt hn hq
    have := natDegree_mul_le (p:=p) (q:=q)
    omega
  funext i
  rw [Pi.mul_apply,Rank39.read_value,Rank39.read_value,Rank39.read_value,eval_mul,Pi.mul_apply,mul_mul_mul_comm]

theorem common_string [IsAlgClosed K] (h : DualPencil M N P)
    (live : ∀ i, active M i) (m n : ℕ) (hm : finrank K M = m) (hn : finrank K N = n)
    (size : finrank K (M*N) = m+n-1) :
    ∃ t w z : I → K, M = evaluated t w m ∧ N = evaluated t z n ∧
      M*N = evaluated t (w*z) (m+n-1) := by
  have dp := h.dim
  have pos := h.first.left
  have pos' := h.second.left
  have activeP (i : I) : active P i := by
    by_contra bad
    obtain ⟨x,hx,xn⟩ := live i
    have two : 2 ≤ Fintype.card I := pos.trans ((Submodule.finrank_le M).trans_eq
      (Module.finrank_fintype_fun_eq_card (R:=K)))
    let _ := Fintype.one_lt_card_iff_nontrivial.mp two
    obtain ⟨j,ij⟩ := exists_ne i
    let R := (LinearMap.proj j : (I → K) →ₗ[K] K).domRestrict P
    have drop : R.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self,dp];decide)
    obtain ⟨v,hv,vn⟩ := R.ker.ne_bot_iff.mp drop
    exact vn (Subtype.ext (h.sep _ v.property j i ij hv (by_contra fun e => bad ⟨_,v.property,e⟩)))
  obtain ⟨x,hx,xn,unit⟩ := live_element P Set.univ (by omega) (fun i _ => activeP i)
  let u : P := ⟨x,hx⟩
  have out : ¬ (⊤ : Submodule K P) ≤ Submodule.span K {u} := by
    intro sub
    have d := Submodule.finrank_mono sub
    rw [finrank_top,finrank_span_singleton (show u ≠ 0 from fun h => xn (congrArg Subtype.val h))] at d
    omega
  obtain ⟨v,_,vn⟩ := Set.not_subset.mp out
  obtain ⟨w,hw⟩ := string_code h.first dp u v (fun i => unit i (Set.mem_univ _)) vn m hm
  obtain ⟨z,hz⟩ := string_code h.second dp u v (fun i => unit i (Set.mem_univ _)) vn n hn
  refine ⟨v.val/u.val,w,z,hw,hz,polynomial_codes _ _ size _ _ ?_⟩
  rw [hw,hz]
  exact product_code _ _ _ _ _ (by omega) (by omega)

end
end Length39.Small.Strings

#print axioms Length39.Small.Strings.common_string


/-! Choose exactly two more projected directions than the dimension
of the full product. A word supported on at most two directions is
already excluded by the line budget. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

omit [Fintype I] in
theorem representatives {B : Type*} (p : I → B) (S : Set I) :
    ∃ G : Set I, G ⊆ S ∧ Set.InjOn p G ∧ p '' G = p '' S := by
  let T := p '' S
  choose r hr he using fun t : T => t.property
  refine ⟨Set.range r,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hr t
  · rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ h
    exact congrArg r (Subtype.ext ((he t).symm.trans (h.trans (he u))))
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨_,hr t,rfl⟩
  intro t ht
  exact ⟨_,Set.mem_range_self (f:=r) ⟨t,ht⟩,he ⟨t,ht⟩⟩

theorem transfer_zero (fr : Frame a η J R)
    (p : MinProduct (Rank344.M a η) (Rank344.D a η))
    (i j : I) (ha : i ∈ firstActive a η) (eq : evalLabel a η J i = evalLabel a η J j)
    (x : I → K) (hx : x ∈ Rank344.E a η) (zero : x i = 0) : x j = 0 := by
  have same (m : I → K) (hm : m ∈ Rank344.M a η) : m i = m j := by
    obtain ⟨A,hA,rfl⟩ := hm
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η fr.hη ⟨A,hA⟩
    rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    change words a η u i = words a η u j
    rw [words_apply,words_apply,lp_eq a η J fr.hg i j eq]
  have one := M_sub a η J fr.h1
  have pass := (p.shorten_left i ⟨1,one,one_ne_zero⟩ ha).1
  have sub : cut (Rank344.M a η) i * Rank344.D a η ≤
      (LinearMap.proj j : (I → K) →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro m hm y hy
    obtain ⟨h,hz⟩ := (mem_cut _ _ _).mp hm
    change m j * y j = 0
    rw [← same m h,hz,zero_mul]
  rw [pass] at sub
  exact sub ((mem_cut _ _ _).mpr ⟨hx,zero⟩)

theorem enough_points [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (p : MinProduct (Rank344.M a η) (Rank344.D a η))
    (high : 5 ≤ finrank K (Rank344.E a η)) :
    ∃ S : Set I, S ⊆ firstActive a η ∧ separates (Rank344.M a η) S ∧
      S.ncard = finrank K (Rank344.E a η) + 2 := by
  let L := evalLabel a η J
  obtain ⟨G,sub,inj,cov⟩ := representatives L (firstActive a η)
  have eq : (L '' firstActive a η).ncard ≤ G.ncard := by
    rw [← cov]
    exact Set.ncard_image_le
  have cap : 8 ≤ G.ncard := (first_directions rect rd hr high).trans eq
  obtain ⟨B,bg,db⟩ := Set.exists_subset_card_eq (by omega : 2 ≤ G.ncard)
  let T := G \ B
  let E := Rank344.E a η
  have inject : Function.Injective ((evSet K T).domRestrict E) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let U := {i | x.val i ≠ 0}
    have small : L '' U ⊆ L '' B := by
      rintro _ ⟨i,hi,rfl⟩
      have act : i ∈ firstActive a η := (product_coord_nonzero_iff _ _
        (M_sub _ _ _ rd.core.h1) i).mp ⟨_,x.property,hi⟩
      obtain ⟨j,hj,e⟩ := cov.ge (show L i ∈ L '' firstActive a η from ⟨_,act,rfl⟩)
      by_cases b : j ∈ B
      · exact ⟨j,b,e⟩
      have zero : x.val j = 0 := congrFun hx ⟨j,hj,b⟩
      exact (hi (transfer_zero rd.core p j i (sub hj) e _ x.property zero)).elim
    have d := ((Set.ncard_le_ncard small).trans (Set.ncard_image_le (s:=B) (f:=L))).trans_eq db
    exact Subtype.ext (two_points rect rd hr U d _ (mul_conductor_le _ _ x.property)
      (fun i h => not_not.mp h))
  have num := LinearMap.finrank_le_finrank_of_injective inject
  rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard,
    show T = G \ B from rfl,Set.ncard_sdiff bg,db] at num
  obtain ⟨S,sg,ds⟩ := Set.exists_subset_card_eq
    (show finrank K (Rank344.E a η) + 2 ≤ G.ncard by change finrank K E + 2 ≤ _;omega)
  refine ⟨S,sg.trans sub,?_,ds⟩
  intro i hi j hj ij
  have diff : evalLabel a η J i ≠ evalLabel a η J j := fun e => ij (inj (sg hi) (sg hj) e)
  obtain ⟨m,hm⟩ := Function.ne_iff.mp diff
  have one := rd.core.h1
  refine ⟨m.val - m.val j • 1,M_sub a η J (Submodule.sub_mem _ m.property
    (Submodule.smul_mem _ _ one)),?_,?_⟩
  · simpa using (sub_ne_zero.mpr (show m.val i ≠ m.val j from hm))
  simp

end
end Length39.Small

#print axioms Length39.Small.enough_points


/-! Lift a common polynomial representation to the original codes. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {M N : Submodule K (I → K)} {S : Set I}

theorem sample_equiv (h : interpolates M S) (size : finrank K M ≤ S.ncard)
    (k : ℕ) (d : finrank K M = k) (t w : S → K)
    (evals : punctured M S = Strings.evaluated t w k) :
    ∃ A : ↥(degreeLT K k) ≃ₗ[K] M, ∀ p, evSet K S (A p).val = Rank39.values t w p.val := by
  let R := (evSet K S).domRestrict M
  let T := (Rank39.values t w).domRestrict (degreeLT K k)
  have eq : T.range = R.range := by
    rw [LinearMap.range_domRestrict,LinearMap.range_domRestrict]
    exact evals.symm
  have rinj := h.inj S le_rfl size
  let B := T.codRestrict R.range (fun p => eq ▸ LinearMap.mem_range_self T p)
  have onto : Function.Surjective B := by
    intro x
    obtain ⟨y,hy⟩ := eq.ge x.property
    exact ⟨y,Subtype.ext hy⟩
  have inj : Function.Injective B := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr onto
    rw [Rank39.polynomial_dim,LinearMap.finrank_range_of_inj rinj,d]
  let A := LinearEquiv.ofInjective R rinj
  refine ⟨(LinearEquiv.ofBijective B ⟨inj,onto⟩).trans A.symm,fun p => ?_⟩
  exact congrArg Subtype.val (A.apply_symm_apply (B p))

theorem multiplicative_code [IsAlgClosed K] (prod : MinProduct M N)
    (ma : ∀ i ∈ S, active M i) (na : ∀ i ∈ S, active N i)
    (sep : separates M S) (size : S.ncard = finrank K (M*N) + 2)
    (m n : ℕ) (hm : finrank K M = m) (hn : finrank K N = n) :
    ∃ (A : ↥(degreeLT K m) ≃ₗ[K] M) (B : ↥(degreeLT K n) ≃ₗ[K] N)
      (C : ↥(degreeLT K (m+n-1)) ≃ₗ[K] (M*N)),
      ∀ p q h, h.val = p.val * q.val → (C h).val = (A p).val * (B q).val := by
  have l := prod.left
  have r := prod.right
  have tight := prod.tight
  have mp := prod.interpolate_left ma na sep
  have np := prod.swap.interpolate_left na ma (prod.separate_right ma na sep)
  have ep := prod.interpolate ma na sep
  have du := dual_pencil prod ma na sep size
  have live (i : S) : active (punctured M S) i := by
    obtain ⟨x,hx,xn⟩ := ma _ i.property
    exact ⟨_,Submodule.mem_map_of_mem hx,xn⟩
  have dm : finrank K (punctured M S) = m := (mp.dim (by omega)).trans hm
  have dn : finrank K (punctured N S) = n := (np.dim (by omega)).trans hn
  have de : finrank K (punctured M S * punctured N S) = m+n-1 := by
    rw [puncture_mul,ep.dim (by omega)]
    omega
  obtain ⟨t,w,z,x,y,h⟩ := Strings.common_string du live m n dm dn de
  rw [puncture_mul] at h
  obtain ⟨A,ha⟩ := sample_equiv mp (by omega) m hm t w x
  obtain ⟨B,hb⟩ := sample_equiv np (by omega) n hn t z y
  obtain ⟨C,hc⟩ := sample_equiv ep (by omega) (m+n-1) (by omega) t (w*z) h
  refine ⟨A,B,C,?_⟩
  intro p q h eq
  have inE := Submodule.mul_mem_mul (A p).property (B q).property
  apply congrArg Subtype.val (show C h = ⟨_,inE⟩ from ?_)
  apply ep.inj S le_rfl (by omega)
  change evSet K S (C h).val = evSet K S (A p).val * evSet K S (B q).val
  rw [hc,ha,hb,eq]
  funext i
  rw [Pi.mul_apply,Rank39.read_value,Rank39.read_value,Rank39.read_value,eval_mul,Pi.mul_apply,mul_mul_mul_comm]

end
end Length39.Small

#print axioms Length39.Small.multiplicative_code


/-! A table of products constant on each antidiagonal represents
a linear map on ordinary polynomial products. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def mon (K : Type*) [Field K] (n k : ℕ) : ↥(degreeLT K n) :=
  if h : k < n then ⟨X ^ k,Rank39.polynomial_mem (by rw [natDegree_X_pow]; exact h)⟩ else 0

theorem mon_val {n k : ℕ} (h : k < n) : (mon K n k).val = X ^ k := by
  simp [mon,h]

theorem mon_sum {n : ℕ} (p : ↥(degreeLT K n)) :
    p = ∑ i : Fin n, p.val.coeff i.val • mon K n i.val := by
  apply (degreeLTEquiv K n).injective
  funext i
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul,Pi.smul_apply]
    change p.val.coeff i.val = p.val.coeff i.val * (mon K n i.val).val.coeff i.val
    rw [mon_val i.isLt,coeff_X_pow_self,mul_one]
  intro j _ h
  rw [map_smul,Pi.smul_apply]
  change p.val.coeff j.val * (mon K n j.val).val.coeff i.val = 0
  simp [mon_val j.isLt,coeff_X_pow,
    show i.val ≠ j.val from fun e => h (Fin.ext e.symm)]

def moments (n : ℕ) (v : ℕ → V K) : K[X] →ₗ[K] V K :=
  ∑ i ∈ Finset.range n, (lcoeff K i).smulRight (v i)

theorem moments_monomial {n i : ℕ} (h : i < n) (v : ℕ → V K) :
    moments n v (X ^ i) = v i := by
  unfold moments
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h)]
  · change (X^i : K[X]).coeff i • v i = _
    rw [coeff_X_pow_self,one_smul]
  intro j _ e
  change (X^i : K[X]).coeff j • v j = _
  simp [coeff_X_pow,e]

structure MonomialTable (E : Submodule K (M4 K)) (r : ℕ) where
  P : V K ≃ₗ[K] ↥(degreeLT K 4)
  C : ↥(degreeLT K (r+3)) ≃ₗ[K] E
  symm : ∀ i l j : ℕ, i < 4 → l < 4 → j < r →
    P.symm (mon K 4 i) ᵥ* (C (mon K (r+3) (l+j))).val =
      P.symm (mon K 4 l) ᵥ* (C (mon K (r+3) (i+j))).val

namespace MonomialTable
variable {E : Submodule K (M4 K)} (A : MonomialTable E r)

def atPair (i k : ℕ) : V K := A.P.symm (mon K 4 i) ᵥ* (A.C (mon K (r+3) k)).val

def atSum (n : ℕ) : V K := A.atPair (n-(r+2)) (n-(n-(r+2)))

theorem step (hr : 2 ≤ r) (i k : ℕ) (hi : i+1 < 4) (hk : k+1 < r+3) :
    A.atPair (i+1) k = A.atPair i (k+1) := by
  let j := k-3
  let l := k-j
  have h1 : l < 4 := by unfold l j;omega
  have h2 : j+1 < r := by unfold j;omega
  have e : l+j = k := by unfold l j;omega
  have s := A.symm (i+1) l j hi h1 (by omega)
  have t := A.symm i l (j+1) (by omega) h1 h2
  rw [show l+(j+1) = k+1 by omega,show i+(j+1) = i+1+j by omega] at t
  rw [e] at s
  exact s.trans t.symm

theorem antidiagonal (hr : 2 ≤ r) (i k : ℕ) (hi : i < 4) (hk : k < r+3) :
    A.atPair i k = A.atSum (i+k) := by
  induction i generalizing k with
  | zero =>
    unfold atSum
    rw [zero_add,show k-(r+2) = 0 by omega,Nat.sub_zero]
  | succ i ih =>
    by_cases h : k+1 < r+3
    · rw [A.step hr i k hi h,ih (k+1) (by omega) h,show i+1+k = i+(k+1) by omega]
    unfold atSum
    rw [show i+1+k-(r+2) = i+1 by omega,show i+1+k-(i+1) = k by omega]

theorem by_product (hr : 2 ≤ r) (p : ↥(degreeLT K 4)) (h : ↥(degreeLT K (r+3))) :
    A.P.symm p ᵥ* (A.C h).val = moments (r+6) A.atSum (p.val*h.val) := by
  rw [mon_sum p,map_sum,sum_vecMul,Submodule.coe_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_vecMul,Submodule.coe_smul_of_tower,smul_mul_assoc,map_smul]
  apply congrArg (_ • ·)
  rw [mon_sum h,map_sum,Submodule.coe_sum,vecMul_sum,Submodule.coe_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,Submodule.coe_smul_of_tower,vecMul_smul,Submodule.coe_smul_of_tower,
    mul_smul_comm,map_smul]
  apply congrArg (_ • ·)
  rw [mon_val i.isLt,mon_val k.isLt,← pow_add,moments_monomial (by omega)]
  exact A.antidiagonal hr _ _ i.isLt k.isLt

def model (hr : 2 ≤ r) : PolynomialModel E r where
  P := A.P
  C := A.C
  L := moments (r+6) A.atSum
  read u h := by
    simpa only [LinearEquiv.symm_apply_apply] using A.by_product hr (A.P u) h

end MonomialTable
end
end Length39.Small

#print axioms Length39.Small.MonomialTable.model


/-! The physical space of a minimal first product is represented by
the moments of a polynomial multiplication table. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Polynomial
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem word_equiv (a : Square K I) (η : V K) (hη : η ≠ 0) :
    ∃ W : V K ≃ₗ[K] Rank344.M a η, ∀ v, (W v).val = words a η v := by
  let F := (words a η).codRestrict (Rank344.M a η) (words_mem a η)
  have inj : Function.Injective F :=
    fun _ _ e => words_injective _ _ hη (congrArg Subtype.val e)
  have onto : Function.Surjective F := by
    rintro ⟨_,A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hη ⟨A,hA⟩
    exact ⟨u,Subtype.ext (congrArg a.toCoefficients.alpha (congrArg Subtype.val hu))⟩
  exact ⟨LinearEquiv.ofBijective F ⟨inj,onto⟩,fun _ => rfl⟩

theorem physical_equiv (a : Square K I) (η : V K) :
    ∃ W : Rank344.Phys a η ≃ₗ[K] Rank344.E a η,
      ∀ v, (W v).val = a.toCoefficients.gamma v.val := by
  let F := (a.toCoefficients.gamma.domRestrict (Rank344.Phys a η)).codRestrict
    (Rank344.E a η) (fun x => x.property)
  have inj : Function.Injective F :=
    fun _ _ e => Subtype.ext (a.gamma_injective (congrArg Subtype.val e))
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Rank344.dim_phys a η)).mp inj
  exact ⟨LinearEquiv.ofBijective F ⟨inj,onto⟩,fun _ => rfl⟩

theorem model_of_minimal [IsAlgClosed K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) (mx : Five39.Maximal a η)
    (r : ℕ) (low : 2 ≤ r) (d : finrank K (Rank344.D a η) = r)
    (e : finrank K (Rank344.E a η) = r+3) :
    Nonempty (PolynomialModel (Rank344.Phys a η) r) := by
  obtain ⟨W,w⟩ := word_equiv a η rd.core.hη
  obtain ⟨Y,y⟩ := physical_equiv a η
  have four : finrank K (Rank344.M a η) = 4 := by
    rw [← W.finrank_eq]
    simp [V]
  have high : 5 ≤ finrank K (Rank344.E a η) := by omega
  have prod : MinProduct (Rank344.M a η) (Rank344.D a η) := by
    refine ⟨by omega,by omega,?_,first_injective rect rd hr mx high (by omega)⟩
    change finrank K (Rank344.E a η) + 1 = _
    omega
  obtain ⟨S,sub,sep,ds⟩ := enough_points rect rd hr prod high
  have ma : ∀ i ∈ S, active (Rank344.M a η) i :=
    fun _ _ => ⟨1,M_sub _ _ _ rd.core.h1,one_ne_zero⟩
  have na : ∀ i ∈ S, active (Rank344.D a η) i := fun _ h => sub h
  have codes := multiplicative_code prod ma na sep ds 4 r four d
  rw [show 4+r-1 = r+3 by omega] at codes
  obtain ⟨A,B,C,law⟩ := codes
  let P := W.trans A.symm
  let T := C.trans Y.symm
  have read (i j : ℕ) (hi : i < 4) (hj : j < r) :
      (T (mon K (r+3) (i+j))).val = a.conductorMatrix (coordinateHyperplane η)
        (B (mon K r j)) (hyperplaneInput η (P.symm (mon K 4 i))) := by
    apply a.gamma_injective
    rw [← y,a.gamma_conductorMatrix]
    change (Y (Y.symm (C _))).val = words a η (W.symm (A _)) * _
    rw [LinearEquiv.apply_symm_apply,← w,LinearEquiv.apply_symm_apply]
    exact law _ _ _ (by rw [mon_val (by omega : i+j < r+3),mon_val hi,mon_val hj,pow_add])
  have symm : ∀ i l j : ℕ, i < 4 → l < 4 → j < r →
      P.symm (mon K 4 i) ᵥ* (T (mon K (r+3) (l+j))).val =
        P.symm (mon K 4 l) ᵥ* (T (mon K (r+3) (i+j))).val := by
    intro i l j hi hl hj
    rw [read l j hl hj,read i j hi hj]
    exact a.conductorMatrix_hyperplane_reciprocity η rd.core.hη _ _ _
  exact ⟨MonomialTable.model ⟨P,T,symm⟩ low⟩

end
end Length39.Small

#print axioms Length39.Small.model_of_minimal

