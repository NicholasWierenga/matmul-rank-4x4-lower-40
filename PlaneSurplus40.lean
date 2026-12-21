module

public import NoFixedRowWide40
public import ReverseColumns40

@[expose] public section

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}



section
variable {U X Y D : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup D] [Module K D]

/-- A family of symmetrizers with pointwise collinear values spans at most one dimension. -/
theorem collinear (A : U →ₗ[K] X →ₗ[K] Y)
    (free : ∀ x, (∀ u, A u x = 0) → x = 0) (G : D →ₗ[K] U →ₗ[K] X)
    (hs : ∀ d u v, A u (G d v) = A v (G d u))
    (small : ∀ u, finrank K (G.flip u).range ≤ 1) : finrank K G.range ≤ 1 := by
  by_contra! big
  let _ : AddCommGroup G.range := Submodule.addCommGroup (R:=K) _
  have cap (u : U) : finrank K (G.range.subtype.flip u).range ≤ 1 := by
    refine (Submodule.finrank_mono ?_).trans (small u)
    rintro _ ⟨⟨_,d,rfl⟩,rfl⟩
    exact ⟨d,rfl⟩
  obtain ⟨L,dl,values⟩ := rank_one_image G.range.subtype.flip big cap (by
    intro x h
    exact Subtype.ext (LinearMap.ext h))
  obtain ⟨x,hx,xn⟩ := L.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dl.ge)
  obtain ⟨u,hu⟩ := not_forall.mp (mt (free x) xn)
  have line : Submodule.span K {x} = L := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (by rw [finrank_span_singleton xn,dl])
  have inj : Function.Injective (G.range.subtype.flip u) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨_,d,rfl⟩ e
    change G d u = 0 at e
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have mem : G d v ∈ L := values v ⟨⟨_,d,rfl⟩,rfl⟩
    rw [← line] at mem
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp mem
    have z : k • A u x = 0 := by rw [← map_smul,hk,hs,e,map_zero]
    have kn := (smul_eq_zero.mp z).resolve_right hu
    change G d v = 0
    rw [← hk,kn,zero_smul]
  have hi := cap u
  rw [LinearMap.finrank_range_of_inj inj] at hi
  exact (not_lt.mpr hi) big

theorem large_pair [FiniteDimensional K D] (A : U →ₗ[K] X →ₗ[K] Y)
    (free : ∀ x, (∀ u, A u x = 0) → x = 0) (G : D →ₗ[K] U →ₗ[K] U →ₗ[K] X)
    (hs : ∀ d u v, G d u v = G d v u)
    (hs' : ∀ d w u v, A u (G d w v) = A v (G d w u))
    (inj : Function.Injective G) (high : 2 ≤ finrank K D) :
    ∃ u v, 2 ≤ finrank K ((G.flip u).flip v).range := by
  by_contra! narrow
  have low : ∀ u, finrank K (G.flip u).range ≤ 1 := by
    intro u
    exact collinear A free (G.flip u) (fun d => hs' d u)
      (fun v => Nat.le_of_lt_succ (narrow u v))
  have lim := collinear (LinearMap.id (M:=U →ₗ[K] X) (R:=K)).flip
    (fun x h => LinearMap.ext h) G (fun d u v => hs d v u) low
  rw [LinearMap.finrank_range_of_inj inj] at lim
  omega
end

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.large_pair

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}



section
variable {U X Y : Type*} [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]
  [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]

theorem rank_persists (A : U →ₗ[K] X →ₗ[K] Y) (n : ℕ) :
    OpenLine K {u | n ≤ finrank K (A u).range} := by
  intro u hu v
  change n ≤ finrank K (A u).range at hu
  have fin := (kernel_open A (finrank K (A u).ker)) u (le_refl (finrank K (A u).ker)) v
  apply fin.subset
  intro k h bad
  change ¬ n ≤ finrank K (A (u + k • v)).range at h
  change finrank K (A (u + k • v)).ker ≤ finrank K (A u).ker at bad
  have e := (A u).finrank_range_add_finrank_ker
  have d := (A (u+k • v)).finrank_range_add_finrank_ker
  omega

theorem pick_rank [Infinite K] {T : Set U} (op : OpenLine K T) (ne : T.Nonempty)
    (A : U →ₗ[K] X →ₗ[K] Y) (n : ℕ) {u : U} (hi : n ≤ finrank K (A u).range) :
    ∃ v ∈ T, n ≤ finrank K (A v).range := by
  obtain ⟨x,hx⟩ := ne
  have fin := (op x hx (-u)).union (finite_drop (A u) (A x))
  obtain ⟨t,ht⟩ := fin.exists_notMem
  refine ⟨x+t • (-u),by_contra (fun h => ht (.inl h)),?_⟩
  rw [map_add,map_smul,map_neg,smul_neg,← sub_eq_add_neg]
  exact hi.trans (le_of_not_gt (fun h => ht (.inr h)))

theorem spread [Infinite K] {T : Set U} (op : OpenLine K T) (ne : T.Nonempty)
    (A : U →ₗ[K] Y) {L : Submodule K Y} (good : ∀ u ∈ T, A u ∈ L) (v : U) :
    A v ∈ L := by
  obtain ⟨u,hu⟩ := ne
  obtain ⟨t,tn,ht⟩ := op.line u hu v
  apply (Submodule.smul_mem_iff L tn).mp
  have z := good _ ht
  rw [map_add,map_smul] at z
  exact (L.add_mem_iff_right (good _ hu)).mp z

theorem affine_open (Q : U → X →ₗ[K] Y)
    (aff : ∀ x y, ∃ B, ∀ t : K, Q (x+t • y) = Q x + t • B)
    (n : ℕ) : OpenLine K {u | finrank K (Q u).ker ≤ n} := by
  intro x hx y
  obtain ⟨B,e⟩ := aff x y
  let P : (K × K) →ₗ[K] X →ₗ[K] Y :=
    ((LinearMap.fst K K K).smulRight (Q x)) + ((LinearMap.snd K K K).smulRight B)
  have h (t : K) : P ((1,0) + t • (0,1)) = Q (x+t • y) := by simp [P,e]
  have h0 : P (1,0) = Q x := by simp [P]
  have op := kernel_open P n (1,0) (by change finrank K (P (1,0)).ker ≤ n; rwa [h0]) (0,1)
  apply op.subset
  intro t ht
  change ¬ finrank K (P ((1,0) + t • (0,1))).ker ≤ n
  rw [h]
  exact ht
end


end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.pick_rank

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}


variable {U X Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]


def liftTest (A : U →ₗ[K] X →ₗ[K] Y) (u : U) :
    X × (U →ₗ[K] X) →ₗ[K] U →ₗ[K] Y :=
  A.flip.comp (LinearMap.fst K X _) - ((A u).compRight K).comp (LinearMap.snd K X _)

abbrev adm (A : U →ₗ[K] X →ₗ[K] Y) (u : U) :=
  (liftTest A u).ker.map (LinearMap.fst K X _)

theorem lift_open (A : U →ₗ[K] X →ₗ[K] Y) (n : ℕ) :
    OpenLine K {u | finrank K (liftTest A u).ker ≤ n} := by
  apply affine_open
  intro u v
  refine ⟨- (((A v).compRight K).comp (LinearMap.snd K X (U →ₗ[K] X))),?_⟩
  intro t
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro w
  change A w z.1 - A (u+t • v) (z.2 w) = A w z.1 - A u (z.2 w) + t • (- A v (z.2 w))
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_neg,← sub_eq_add_neg,sub_add_eq_sub_sub]

omit [FiniteDimensional K U] [FiniteDimensional K X] in
theorem adm_iff (A : U →ₗ[K] X →ₗ[K] Y) (u : U) (x : X) :
    x ∈ adm A u ↔ ∀ w, A w x ∈ (A u).range := by
  constructor
  · rintro ⟨⟨x,F⟩,h,rfl⟩ w
    change A.flip x - (A u).comp F = 0 at h
    exact ⟨F w,DFunLike.congr_fun (sub_eq_zero.mp h).symm w⟩
  intro h
  obtain ⟨g,hg⟩ := (A u).rangeRestrict.exists_rightInverse_of_surjective
    (A u).range_rangeRestrict
  let F := g.comp ((A.flip x).codRestrict (A u).range h)
  refine ⟨(x,F),?_,rfl⟩
  change A.flip x - (A u).comp F = 0
  apply sub_eq_zero.mpr
  apply LinearMap.ext
  intro w
  exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨A w x,h w⟩).symm

theorem lift_dim (A : U →ₗ[K] X →ₗ[K] Y) (u : U) :
    finrank K (adm A u) + finrank K U * finrank K (A u).ker =
      finrank K (liftTest A u).ker := by
  let V := (A u).ker
  let T : (U →ₗ[K] V) →ₗ[K] X × (U →ₗ[K] X) :=
    (0 : (U →ₗ[K] V) →ₗ[K] X).prod (V.subtype.compRight K)
  have inj : Function.Injective T := by
    intro M N e
    apply LinearMap.ext
    intro w
    exact Subtype.ext (DFunLike.congr_fun (congrArg Prod.snd e) w)
  have id : (liftTest A u).ker ⊓ (LinearMap.fst K X _).ker = T.range := by
    apply le_antisymm
    · rintro ⟨x,F⟩ ⟨hx,h0⟩
      change x = 0 at h0
      subst x
      change A.flip 0 - (A u).comp F = 0 at hx
      rw [map_zero,zero_sub,neg_eq_zero] at hx
      exact ⟨F.codRestrict V (fun w => DFunLike.congr_fun hx w),rfl⟩
    · rintro _ ⟨M,rfl⟩
      refine ⟨?_,rfl⟩
      change A.flip 0 - (A u).comp (V.subtype.comp M) = 0
      rw [map_zero,zero_sub,neg_eq_zero]
      exact LinearMap.ext (fun w => (M w).property)
  have e := count_kernel (LinearMap.fst K X _) (liftTest A u).ker
  rw [id,LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap] at e
  exact e

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.lift_dim

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}


variable {U X Y : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X] [AddCommGroup Y] [Module K Y]


/-- If all admissible spaces in an open set have dimension two and
contain the corresponding kernels, the pencil forces a fixed plane. -/
theorem fixed_plane [Infinite K] {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (A : U →ₗ[K] X →ₗ[K] Y)
    (G : D →ₗ[K] U →ₗ[K] U →ₗ[K] X)
    (hs : ∀ d u v, G d u v = G d v u)
    (hs' : ∀ d w u v, A u (G d w v) = A v (G d w u))
    (pair : ∃ u v, 2 ≤ finrank K ((G.flip u).flip v).range)
    {T : Set U} (op : OpenLine K T) (ne : T.Nonempty)
    (cap : ∀ u ∈ T, finrank K (adm A u) ≤ 2) :
    ∃ L : Submodule K X, finrank K L = 2 ∧
      ∃ T' : Set U, OpenLine K T' ∧ T'.Nonempty ∧ T' ⊆ T ∧ ∀ u ∈ T', adm A u = L := by
  obtain ⟨u,v,big⟩ := pair
  have sym (u v) : (G.flip u).flip v = (G.flip v).flip u :=
    LinearMap.ext (fun d => hs d u v)
  rw [sym] at big
  obtain ⟨x,hx,bx⟩ := pick_rank op ne (G.flip v).flip 2 big
  rw [sym] at bx
  obtain ⟨y,hy,by'⟩ := pick_rank op ne (G.flip x).flip 2 bx
  let B := (G.flip x).flip
  have sub (w : U) : (B w).range ≤ adm A w := by
    rintro _ ⟨d,rfl⟩
    apply (adm_iff _ _ _).mpr
    exact fun r => ⟨_,(hs' d x r w).symm⟩
  have sub' (w : U) : (B w).range ≤ adm A x := by
    rintro _ ⟨d,rfl⟩
    change G d x w ∈ _
    rw [hs]
    apply (adm_iff _ _ _).mpr
    exact fun r => ⟨_,(hs' d w r x).symm⟩
  refine ⟨adm A x, le_antisymm (cap x hx) (by'.trans (Submodule.finrank_mono (sub' y))),
    T ∩ {w | 2 ≤ finrank K (B w).range}, op.inter (rank_persists B 2),
      ⟨y,hy,by'⟩, (fun _ h => h.1),?_⟩
  rintro w ⟨hw,bw⟩
  exact (Submodule.eq_of_le_of_finrank_le (sub w) ((cap w hw).trans bw)).symm.trans
    (Submodule.eq_of_le_of_finrank_le (sub' w) ((cap x hx).trans bw))

omit [FiniteDimensional K U] in
theorem silent_position [Infinite K] [FiniteDimensional K Y] (A : U →ₗ[K] X →ₗ[K] Y)
    (free : ∀ x, (∀ u, A u x = 0) → x = 0)
    (du : finrank K U = 3) (L : Submodule K X) (dl : finrank K L = 2)
    {T : Set U} (op : OpenLine K T) (ne : T.Nonempty)
    (ker : ∀ u ∈ T, ∃ x ∈ L, x ≠ 0 ∧ A u x = 0) :
    ∃ u : U, u ≠ 0 ∧ ∀ x ∈ L, A u x = 0 := by
  let B := A.compl₂ L.subtype
  have small : ∀ u, finrank K (B u).range ≤ 1 := by
    intro u
    by_contra! high
    obtain ⟨w,hw,bw⟩ := pick_rank op ne B 2 high
    obtain ⟨x,hx,xn,eq⟩ := ker w hw
    have nz : (B w).ker ≠ ⊥ := (B w).ker.ne_bot_iff.mpr
      ⟨⟨x,hx⟩,eq,fun e => xn (congrArg Subtype.val e)⟩
    have hi := Submodule.one_le_finrank_iff.mpr nz
    have h := (B w).finrank_range_add_finrank_ker
    omega
  obtain ⟨M,dm,all⟩ := rank_one_image B dl.ge small
    (fun x h => Subtype.ext (free x.val h))
  let C : U →ₗ[K] L →ₗ[K] M :=
    ⟨⟨fun u => (B u).codRestrict M (fun x => all u ⟨x,rfl⟩),
      by intro u v; exact LinearMap.ext (fun x => Subtype.ext (DFunLike.congr_fun (B.map_add u v) x))⟩,
      by intro t u;exact LinearMap.ext (fun x => Subtype.ext (DFunLike.congr_fun (B.map_smul t u) x))⟩
  have no : C.ker ≠ ⊥ := by
    intro e
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp e)
    rw [du,Module.finrank_linearMap,dl,dm] at h
    contradiction
  obtain ⟨u,hu,un⟩ := C.ker.ne_bot_iff.mp no
  exact ⟨u,un,fun x hx =>
    congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp hu) (⟨x,hx⟩ : L))⟩

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.silent_position

namespace Length39.WideFour.Panel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


variable {J : Chart K} {R : Test K} {c : I → Kˣ}
  {u v w : P3 K} {x y : V K}



theorem pencil_row (a : Square K I) (η : V K) (J : Chart K) (hn : η ≠ 0)
    (d : D3 a η J) (w : P3 K) : pencil a η J d w = slice a η J d (w ᵥ* J) := by
  apply LinearMap.ext
  intro v
  rw [pencil_sym a η J hn _ ⟨d,rfl⟩, slice_eq]
  change rowLinearEquiv (J * first a η J d v) w = _
  rw [rowLinearEquiv_apply,vecMulLinear_apply,vecMul_vecMul]

variable [IsAlgClosed K] (P : Panel a η S f c J R)
include P

theorem force_fixed
    (free : ∀ x, (∀ u, viewAt a η J u x = 0) → x = 0)
    {T : Set (P3 K)} (op : OpenLine K T) (ne : T.Nonempty)
    (cap : ∀ u ∈ T, finrank K (adm (viewAt a η J) u) ≤ 2)
    (ker : ∀ u ∈ T, (viewAt a η J u).ker ≤ adm (viewAt a η J) u) : False := by
  let A := viewAt a η J
  let G := pencil (a.rescale c) η J
  have hs : ∀ d u v, G d u v = G d v u :=
    fun d => pencil_sym _ _ _ P.rd.core.hη _ ⟨d,rfl⟩
  have hs' : ∀ d w u v, A u (G d w v) = A v (G d w u) := by
    intro d w
    unfold G
    rw [pencil_row _ _ _ P.rd.core.hη]
    exact symm d _
  have inj : Function.Injective G := Small.pencil_faithful P.box.rect P.rd P.box.data.size (by
    rw [projected_dimension _ _ _ _ _ _ P.rd (P.box.data.win.center _ P.hf).1,
      P.box.data.win.dim _ P.hf])
  have pair := large_pair A free G hs hs' inj P.first_big
  obtain ⟨L,dl,T',op',ne',sub,m⟩ := fixed_plane A G hs hs' pair op ne cap
  have hit : ∀ u ∈ T', ∃ x ∈ L, x ≠ 0 ∧ A u x = 0 := by
    intro u hu
    have nz : (A u).ker ≠ ⊥ := mt LinearMap.ker_eq_bot.mp (P.box.singular _)
    obtain ⟨x,hx,xn⟩ := (A u).ker.ne_bot_iff.mp nz
    exact ⟨x,(m u hu).le (ker u (sub hu) hx),xn,hx⟩
  obtain ⟨u,un,zero⟩ := silent_position A free (by simp) L dl op' ne' hit
  apply un
  apply detects P.box P.hf P.rd P.first_big
  intro d x
  let M := slice (a.rescale c) η J d x
  have h : M ∈ symmSpace a η J := symm d x
  have all : ∀ v ∈ T', M v ∈ L := by
    intro v hv
    rw [← m v hv,adm_iff]
    exact fun w => ⟨_,(h w v).symm⟩
  rw [← slice_eq]
  apply free
  intro v
  rw [h v u]
  exact zero _ (spread op' ne' M all v)

theorem surplus (free : ∀ x, (∀ u, viewAt a η J u x = 0) → x = 0)
    (peak : finrank K (viewAt a η J u).ker ≤ 1) :
    3 ≤ finrank K (adm (viewAt a η J) u) := by
  let A := viewAt a η J
  have lo (x : V K) : 1 ≤ finrank K (response a η x).ker :=
    Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp (P.box.singular _))
  by_contra! small
  let T := {w | finrank K (A w).ker ≤ 1} ∩ {w | finrank K (liftTest A w).ker ≤ 5}
  have op : OpenLine K T := (kernel_open A 1).inter (lift_open A 5)
  have count (w : P3 K) : finrank K (adm A w) + 3 * finrank K (A w).ker =
      finrank K (liftTest A w).ker := by simpa [P3] using lift_dim A w
  have ne : T.Nonempty := by
    refine ⟨u,peak,?_⟩
    change finrank K (liftTest A u).ker ≤ 5
    change finrank K (adm A u) < 3 at small
    change finrank K (A u).ker ≤ 1 at peak
    rw [← count];omega
  apply P.force_fixed free op ne
  · rintro w ⟨_,hi⟩
    change finrank K (liftTest A w).ker ≤ 5 at hi
    have ge : 1 ≤ finrank K (A w).ker := lo _
    change finrank K (adm A w) ≤ 2
    rw [← count] at hi;omega
  rintro w ⟨hw,_⟩
  have p : Second.Peak (response a η) (J.vecMulLinear w) := by
    intro v
    have h := (response a η v).finrank_range_add_finrank_ker
    have e := (response a η (J.vecMulLinear w)).finrank_range_add_finrank_ker
    change finrank K (response a η (J.vecMulLinear w)).ker ≤ 1 at hw
    have low := lo v
    omega
  intro x hx
  apply (adm_iff _ _ _).mpr
  exact fun y => Second.peak_move p (J.vecMulLinear y) x hx

end
end Length39.WideFour.Panel

#print axioms Length39.WideFour.Panel.surplus
