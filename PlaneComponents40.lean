module

public import CommonTarget40
public import FirstDefect40
public import FirstPoint40

@[expose] public section

/-! When the full first product has two rows, use the eight-dimensional
subcode of outputs on these rows. Its projected conductors give at
least two independent defect values in every direction. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


abbrev rowCode (a : Square K I) (η : V K) :=
  (rowBlock (rowSpace a η)).map a.toCoefficients.gamma
abbrev residue (a : Square K I) (η : V K) := (I → K) ⧸ rowCode a η

def codeDefect (a : Square K I) (η : V K) :
    (I → K) →ₗ[K] V K →ₗ[K] residue a η where
  toFun z := (rowCode a η).mkQ.comp ((LinearMap.mulRight K z).comp (words a η))
  map_add' z w := by
    apply LinearMap.ext
    intro v
    change (rowCode a η).mkQ (words a η v * (z+w)) =
      (rowCode a η).mkQ (words a η v * z) + (rowCode a η).mkQ (words a η v * w)
    rw [mul_add,map_add]
  map_smul' t z := by
    apply LinearMap.ext
    intro v
    change (rowCode a η).mkQ (words a η v * (t • z)) = t • (rowCode a η).mkQ (words a η v * z)
    rw [mul_smul_comm,map_smul]

theorem row_code_dim (h : finrank K (rowSpace a η) = 2) :
    finrank K (rowCode a η) = 8 := by
  have inj : Function.Injective (a.toCoefficients.gamma.domRestrict (rowBlock (rowSpace a η))) :=
    fun _ _ e => Subtype.ext (a.gamma_injective e)
  rw [rowCode,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj,
    rowBlock,finrank_matricesInto,Fintype.card_fin,h]

theorem code_ker (hn : η ≠ 0) : (codeDefect a η).ker = Rank344.D a η := by
  apply le_antisymm
  · rw [← FirstFlags.diff_ker hn]
    intro z hz
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    obtain ⟨C,_,eq⟩ := (show words a η x * z ∈ rowCode a η from
      (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hz) x))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨C,eq⟩
  intro z hz
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  apply (Submodule.Quotient.mk_eq_zero (rowCode a η)).mpr
  refine ⟨Cubic.matrix a η ⟨z,hz⟩ x,?_,Cubic.evaluate _ _ ⟨z,hz⟩ _⟩
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨v,rfl⟩
  exact into_rows (matrix_mem _ _ _ _) _

theorem code_fibre (fn : f ≠ 0) (G : Good (a.rescale c) η J R f 3)
    (rows : ∀ w : D3 (a.rescale c) η J, ∀ u, first (a.rescale c) η J w u ∈ rowBlock (rowSpace a η)) :
    fibre (FirstFlags.diff a η) f ≤ fibre (codeDefect a η) f := by
  intro z hz x hx
  have mem : twoScales c z ∈ D3 (a.rescale c) η J := by
    rw [FirstFlags.diff_fibre c fn G.rd]
    exact ⟨z,hz,rfl⟩
  obtain ⟨v,rfl⟩ := (chart_image _ fn _ _ G.rd.core.hR G.rd.hf).ge
    (show x ∈ coordinateHyperplane f from hx)
  let w : D3 (a.rescale c) η J := ⟨_,mem⟩
  apply (Submodule.Quotient.mk_eq_zero (rowCode a η)).mpr
  refine ⟨_,rows w v,?_⟩
  apply (coordinateScale c).injective
  have eq : word (a.rescale c) η J v = (coordinateScale c).symm (words a η (v ᵥ* J)) := by
    change (a.toCoefficients.rescale c).alpha _ = _
    rw [Coefficients.alpha_rescale]
    rfl
  have gamma := gamma_first (a.rescale c) η J w v
  change (a.toCoefficients.rescale c).gamma _ = _ at gamma
  rw [Coefficients.gamma_rescale,LinearMap.comp_apply,eq] at gamma
  exact gamma.trans (scaled_mul c _ z)

theorem code_low [IsAlgClosed K] (A : Boundary a η S) (rect : RectBound K 3 33)
    (h : finrank K (rowSpace a η) = 2) (f : V K) (fn : f ≠ 0) :
    2 ≤ finrank K (targets (codeDefect a η).range f) := by
  apply simple_low _ _ fn
  · obtain ⟨U,op,live,rows⟩ := plane_columns A rect h
    apply fibre_lower (codeDefect a η) _ fn
    intro T t l
    obtain ⟨g,⟨hg,ht⟩,_,_,c,J,R,G,_,sz,_⟩ :=
      A.tight _ (op.inter t) (meet_open _ _ op t live l)
    rw [FirstFlags.diff_fibre c G.fn G.rd,LinearEquiv.finrank_map_eq] at sz
    exact ⟨g,ht,sz.ge.trans (Submodule.finrank_mono (code_fibre G.fn G.toGood
      (rows g hg c J R G.toGood)))⟩
  rw [code_ker A.data.win.prep.hη,A.one]

end
end Length39.Three
#print axioms Length39.Three.code_low

/-! The two-row conductor would give a ten-dimensional extension of
the eight-dimensional output code. Its full conductor has dimension
at least nine. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


theorem cut_estimate (A : Boundary a η S) (h : finrank K (rowSpace a η) = 2)
    (live : Live a η u) :
    finrank K (cutMaps (codeDefect a η).range u) ≤ 7 := by
  let Q := codeDefect a η
  let X := (Q.flip u).ker
  have sub : Q.ker ≤ X := by
    intro x hx
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) u
  have eq : X.map Q = cutMaps Q.range u := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨_,rfl⟩,hx⟩
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact ⟨_,hx,rfl⟩
  let T := LinearMap.mulLeft K (words a η u)
  have inj : Function.Injective T := by
    intro x y he
    exact funext fun i => mul_left_cancel₀ (live i) (congrFun he i)
  have low : X.map T ≤ rowCode a η := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp hx
  have limit := (Submodule.finrank_mono low).trans_eq (row_code_dim h)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (fun _ _ e => Subtype.ext (inj e))] at limit
  have d := count_kernel Q X
  have k : Q.ker = Rank344.D a η := code_ker A.data.win.prep.hη
  rw [inf_eq_right.mpr sub,k,A.one,eq] at d
  change finrank K (cutMaps Q.range u) ≤ 7
  omega

variable {W : Submodule K (residue a η)}

abbrev enlargedCode (a : Square K I) (η : V K) (W : Submodule K (residue a η)) :=
  W.comap (rowCode a η).mkQ

theorem enlarged_sub : rowCode a η ≤ enlargedCode a η W := by
  intro x hx
  change (rowCode a η).mkQ x ∈ W
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx]
  exact W.zero_mem

theorem enlarged_dim (h : finrank K (rowSpace a η) = 2) (dw : finrank K W = 2) :
    finrank K (enlargedCode a η W) = 10 := by
  let N := rowCode a η
  have d := count_kernel N.mkQ (enlargedCode a η W)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show N ≤ enlargedCode a η W from enlarged_sub),
    enlargedCode,Submodule.map_comap_eq,Submodule.range_mkQ,top_inf_eq,dw,
    show finrank K N = 8 from row_code_dim h] at d
  exact d.symm

theorem enlarged_growth (A : Boundary a η S) (dw : finrank K W = 2)
    (all : ∀ f, W ≤ targets (codeDefect a η).range f) :
    9 ≤ finrank K (conductor (enlargedCode a η W) (Rank344.M a η)) := by
  let Q := codeDefect a η
  let X := (mapsInto W).comap Q
  have k : Q.ker = Rank344.D a η := code_ker A.data.win.prep.hη
  have sub : Q.ker ≤ X := by
    intro z hz
    change Q z ∈ mapsInto W
    rw [LinearMap.mem_ker.mp hz]
    exact Submodule.zero_mem _
  have full := includes_maps Q.range W all
  have d := count_kernel Q X
  rw [inf_eq_right.mpr sub,k,A.one] at d
  have eq : X.map Q = mapsInto W := by
    unfold X
    rw [Submodule.map_comap_eq,inf_eq_right.mpr full]
  rw [eq,into_dim,dw] at d
  have inc : X ≤ conductor (enlargedCode a η W) (Rank344.M a η) := by
    intro z hz
    obtain ⟨T,hT⟩ := (show Q z ∈ mapsInto W from hz)
    apply mem_conductor.mpr
    rintro _ ⟨B,hB,rfl⟩
    obtain ⟨x,hx⟩ := hyperplaneInput_surjective η A.data.win.prep.hη ⟨B,hB⟩
    rw [← show (hyperplaneInput η x).val = B from congrArg Subtype.val hx]
    change Q z x ∈ W
    rw [← hT]
    exact (T x).property
  exact d.le.trans (Submodule.finrank_mono inc)

theorem enlarged_orth (p : Prepared a η)
    (all : ∀ f, W ≤ targets (codeDefect a η).range f) :
    enlargedCode a η W ≤ coordinateOrthogonal (B0 a η) := by
  obtain ⟨B,hB,hb⟩ := p.h1
  obtain ⟨r,hr⟩ := hyperplaneInput_surjective η p.hη ⟨B,hB⟩
  have one : words a η r = 1 := (congrArg a.toCoefficients.alpha (congrArg Subtype.val hr)).trans hb
  have ex : ∃ f : V K, f ≠ 0 ∧ f ⬝ᵥ r = 0 := by
    by_cases rn : r = 0
    · obtain ⟨f,fn⟩ := exists_ne (0 : V K)
      exact ⟨f,fn,by rw [rn,dotProduct_zero]⟩
    have e := hyper_dim r rn
    obtain ⟨f,hf,fn⟩ := (coordinateHyperplane r).ne_bot_iff.mp
      (Submodule.one_le_finrank_iff.mp (by omega))
    exact ⟨_,fn,(dotProduct_comm _ _).trans hf⟩
  obtain ⟨f,fn,off⟩ := ex
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  have fv := (dotProduct_comm f v).trans hv
  let N := rowCode a η
  intro y hy
  obtain ⟨z,eq⟩ := (show simple K (residue a η) f (N.mkQ y) ∈ (codeDefect a η).range from all f hy)
  have ev (w : V K) : N.mkQ (words a η w * z) = (f ⬝ᵥ w) • N.mkQ y := DFunLike.congr_fun eq w
  have hz : z ∈ N := by
    have e := ev r
    rw [one,one_mul,off,zero_smul] at e
    exact (Submodule.Quotient.mk_eq_zero _).mp e
  have rest : words a η v * z - y ∈ N := by
    have e := ev v
    rw [fv,one_smul] at e
    apply (Submodule.Quotient.mk_eq_zero N).mp
    rw [← Submodule.mkQ_apply,map_sub,e,sub_self]
  have quiet (m : I → K) (hm : m ∈ Rank344.M a η) (x : I → K) (hx : x ∈ N) :
      m*x ∈ coordinateOrthogonal (B0 a η) := by
    obtain ⟨C,_,rfl⟩ := hx
    exact full_orth a η (Submodule.mul_mem_mul hm ⟨C,rfl⟩)
  have h := (coordinateOrthogonal (B0 a η)).sub_mem
    (quiet _ (words_mem _ _ v) _ hz) (quiet _ p.h1 _ rest)
  rwa [one_mul,sub_sub_cancel] at h

theorem two_extension [IsAlgClosed K] (A : Boundary a η S) (rect : RectBound K 3 33)
    (h : finrank K (rowSpace a η) = 2) :
    ∃ L : Submodule K (I → K), rowCode a η ≤ L ∧
      L ≤ coordinateOrthogonal (B0 a η) ∧ finrank K L = 10 ∧
      9 ≤ finrank K (conductor L (Rank344.M a η)) := by
  obtain ⟨f,hf⟩ := A.data.win.live
  obtain ⟨x,y,xn,yn,out,lx,ly,_⟩ := pair_of_units A.data.win A.data.size hf
  obtain ⟨W,dw,all⟩ := common_target (codeDefect a η).range xn yn out
    (cut_estimate A h lx) (cut_estimate A h ly) (code_low A rect h)
  exact ⟨_,enlarged_sub,enlarged_orth A.data.win.prep all,enlarged_dim h dw,enlarged_growth A dw all⟩

end
end Length39.Three
#print axioms Length39.Three.two_extension

/-! Rank-one multiplier components of a small extension of the row
code have tightly bounded total dimension by the crossed estimate. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

open High39.Growth
open scoped Classical
variable {E L : Submodule K (I → K)} {G : Set I}

theorem rank_at_two (small : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 2) :
    finrank K (evaluated a η G) ≤ 2 := by
  let M := Rank344.M a η
  let T := (coordinateRestriction M G).comp ((words a η).codRestrict M (words_mem a η))
  have sub : evaluated a η G ≤ coordinateOrthogonal T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩ x hx
    have z : words a η x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
    rw [words_apply] at z
    exact z
  have lim := (Submodule.finrank_mono (show T.range ≤ (coordinateRestriction M G).range from by
    rintro _ ⟨x,rfl⟩;exact ⟨⟨_,words_mem a η x⟩,rfl⟩)).trans small
  have hi := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  change finrank K (evaluated a η G) ≤ 4 - finrank K T.ker at hi
  have d := T.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  omega

theorem code_section [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (dim : finrank K (rowSpace a η) = 2) (base : rowCode a η ≤ L)
    (sz : finrank K L = 10) (sub : E ≤ L)
    (small : finrank K (coordinateRestriction (Rank344.M a η) G).range ≤ 2) :
    finrank K (coordinateSection K E G) ≤ 3 := by
  let T := coordinateSection K E G
  let N := rowCode a η
  have inc : T ⊓ N ≤ coordinateSection K a.toCoefficients.gamma.range G := by
    intro y hy
    obtain ⟨C,_,rfl⟩ := hy.2
    exact mem_coordinateSection.mpr ⟨⟨C,rfl⟩,(mem_coordinateSection.mp hy.1).2⟩
  have one := Four.supported_one rect A.win.prep.hn A.size A.max (rank_at_two small)
  rw [(a.supportedTestsEquiv G).finrank_eq] at one
  have low := (Submodule.finrank_mono inc).trans one
  have hi := (Submodule.finrank_mono (show T ⊔ N ≤ L from
    sup_le (inf_le_left.trans sub) base)).trans_eq sz
  have h := Submodule.finrank_sup_add_finrank_inf_eq T N
  rw [show finrank K N = 8 from row_code_dim dim] at h
  change finrank K T ≤ 3
  omega

theorem code_class [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (orth : E ≤ coordinateOrthogonal (B0 a η))
    (same : High39.Last.Class a η G) (nz : coordinateSection K E G ≠ ⊥) :
    G.ncard ≤ 2 ∧ ∀ i ∈ G, (a.U i).rank ≤ 1 := by
  obtain ⟨y,hy,yn⟩ := (coordinateSection K E G).ne_bot_iff.mp nz
  obtain ⟨mem,off⟩ := mem_coordinateSection.mp hy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp yn
  have live : i ∈ G := by_contra fun h => hi (off _ h)
  have size := FirstFlags.small A rect same _ live
  have eq : coordinateProjection K G y = y := by
    funext j
    by_cases hj : j ∈ G
    · simp [hj]
    simp [hj,off _ hj]
  have bad : ¬ ∀ j ∈ G, a.U j = a.U i := by
    intro h
    apply Four.beta_relation a A.size _
      (FirstFlags.proj_pair A.triples size y (show coordinateProjection K G y ∈ _ by
        rw [eq];exact orth mem)) i (by rw [eq];exact hi)
    intro j hj
    rw [eq] at hj
    exact h _ (by_contra fun out => hj (off _ out))
  refine ⟨(Four.split same rect A.win.prep A.size _ live).resolve_left bad,?_⟩
  intro j hj
  by_contra! rank
  have equal (k) (hk : k ∈ G) : a.U k = a.U j :=
    wide_constant A.win.prep j rank k (same j hj k hk)
  exact bad (fun k hk => (equal _ hk).trans (equal _ live).symm)

theorem row_crossed {C : Type*} [Fintype C] (h : finrank K (rowSpace a η) = 2) (sz : finrank K L = 10)
    (base : rowCode a η ≤ L) (sub : E ≤ L)
    (G : C → Set I) (dis : Pairwise (fun c d => Disjoint (G c) (G d)))
    (rank : ∀ c, ∀ i ∈ G c, (a.U i).rank ≤ 1)
    (size : ∀ c, (G c).ncard ≤ 2 * finrank K (coordinateSection K E (G c))) :
    (∑ c, finrank K (coordinateSection K E (G c))) ≤ 4 := by
  let O := ⨆ c, coordinateSection K E (G c)
  let D := O ⊓ rowCode a η
  let H := ⋃ c, G c
  have inc : O ≤ E := iSup_le (fun _ => inf_le_left)
  have dim : finrank K O = ∑ c, finrank K (coordinateSection K E (G c)) :=
    finrank_iSup_eq_sum_of_iSupIndep _ (coordinateSections_iSupIndep E G dis)
  have cap : H.ncard ≤ 2 * finrank K O := by
    let W := Σ c, ↥(G c)
    have cover (i : H) : ∃ c, i.val ∈ G c := Set.mem_iUnion.mp i.property
    choose f hf using cover
    let F : H → W := fun i => ⟨f i,⟨i.val,hf i⟩⟩
    have inj : Function.Injective F := fun _ _ h =>
      Subtype.ext (congrArg (fun w : W => w.2.val) h)
    have le := Fintype.card_le_of_injective F inj
    unfold W at le
    rw [Fintype.card_sigma,Set.fintypeCard_eq_ncard] at le
    rw [dim,Finset.mul_sum]
    apply le.trans
    apply Finset.sum_le_sum
    intro i _
    rw [Set.fintypeCard_eq_ncard]
    exact size i
  have supp : O ≤ coordinateSection K E H := by
    apply iSup_le
    intro c b hb
    obtain ⟨h,hb'⟩ := mem_coordinateSection.mp hb
    exact mem_coordinateSection.mpr ⟨h,fun i hi => hb' i (fun j => hi (Set.mem_iUnion.mpr ⟨c,j⟩))⟩
  have inc' : D ≤ a.reflect.toCoefficients.beta.range := by
    intro z hz
    obtain ⟨C,_,rfl⟩ := hz.2
    refine ⟨C.transpose,?_⟩
    change a.toCoefficients.reflect.beta C.transpose = _
    rw [Coefficients.beta_reflect,transpose_transpose]
  have cost := Four.crossed_section (a:=a.reflect) inc' H
    (fun b hb => (mem_coordinateSection.mp (supp hb.1)).2)
    (fun i hi => by obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hi; exact (rank_transpose _).le.trans (rank c i hc))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq O (rowCode a η)
  rw [row_code_dim h] at eq
  have t := Submodule.finrank_mono (show O ⊔ rowCode a η ≤ L from sup_le (inc.trans sub) base)
  unfold D at cost
  omega

theorem Boundary.not_two [IsAlgClosed K] (A : Boundary a η S) (rect : RectBound K 3 33)
    (dim : finrank K (rowSpace a η) = 2) : False := by
  obtain ⟨L,base,silent,sz,near⟩ := two_extension A rect dim
  let p := A.data.win.prep
  let M := Rank344.M a η
  let E := M * conductor L M
  have sub : E ≤ L := mul_conductor_le M L
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite _
  let w := fun c : C => finrank K (coordinateRestriction M c.val).range - 1
  let G := fun c : C => if w c = 0 ∧ coordinateSection K E c.val ≠ ⊥ then c.val else ∅
  have part (c : C) (i : I) (hi : i ∈ G c) :
      G c = c.val ∧ High39.Last.Class a η c.val ∧ coordinateSection K E c.val ≠ ⊥ := by
    dsimp only [G] at hi ⊢
    split <;> rename_i h
    · have bound := h.1
      unfold w at bound
      exact ⟨rfl,class_of_rank p.h1 (Nat.sub_eq_zero_iff_le.mp bound),h.2⟩
    · rw [ite_eq_right h] at hi
      exact False.elim hi
  have dis : Pairwise (fun c d => Disjoint (G c) (G d)) := by
    have inc (c : C) : G c ⊆ c.val := fun i hi => (part c i hi).1.le hi
    exact fun c d h => (coordinateBlocks_pairwise_disjoint E h).mono (inc c) (inc d)
  have rank (c : C) (i : I) (hi : i ∈ G c) : (a.U i).rank ≤ 1 := by
    obtain ⟨eq,same,nz⟩ := part c i hi
    exact (code_class A.data rect (sub.trans silent) same nz).2 _ (eq.le hi)
  have size (c : C) : (G c).ncard ≤ 2 * finrank K (coordinateSection K E (G c)) := by
    rcases (G c).eq_empty_or_nonempty with empty|⟨i,hi⟩
    · rw [empty,Set.ncard_empty];omega
    obtain ⟨eq,same,nz⟩ := part c i hi
    rw [eq]
    exact (code_class A.data rect (sub.trans silent) same nz).1.trans
      (Nat.mul_le_mul_left 2 (Submodule.one_le_finrank_iff.mpr nz))
  have cap := row_crossed dim sz base sub G dis rank size
  have cost := saturated_total_connectivity_cost M L p.h1
  change (∑ c : C, w c) ≤ finrank K E - finrank K (conductor L M) at cost
  have high := Submodule.finrank_mono sub
  have lb := Submodule.finrank_mono (show conductor L M ≤ E from le_mul_of_one_mem _ _ p.h1)
  change 9 ≤ finrank K (conductor L M) at near
  have charge  :
      finrank K E ≤ (∑ c, finrank K (coordinateSection K E (G c))) +
        3 * (∑ c : C, w c) := by
    rw [← sum_finrank_coordinateComponents E,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases yes : w c = 0 ∧ coordinateSection K E c.val ≠ ⊥
    · rw [show G c = c.val from ite_eq_left yes]
      exact Nat.le_add_right _ _
    by_cases nz : coordinateSection K E c.val = ⊥
    · rw [nz,finrank_bot];omega
    have pos : 1 ≤ w c := Nat.one_le_iff_ne_zero.mpr (fun e => yes ⟨e,nz⟩)
    have d : finrank K (coordinateRestriction M c.val).range ≤ 2 := by
      obtain ⟨_,i,rfl⟩ := c
      exact (saturated_component_restriction_finrank_le M L p.h1 i).trans (by
        change finrank K E - finrank K (conductor L M) + 1 ≤ 2
        omega)
    have lo := code_section A.data rect dim base sz sub d
    have mul := Nat.mul_le_mul_left 3 pos
    omega
  omega

end
end Length39.Three
#print axioms Length39.Three.Boundary.not_two
