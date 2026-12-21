module

public import RegularOp40
public import RegularPoly40

@[expose] public section

/-! Ambient first-conductor coordinates in a varying hyperplane. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}

def firstWords (a : Square K I) (η : V K) : (I → K) →ₗ[K] V K →ₗ[K] (I → K) :=
  ((LinearMap.mul K (I → K)).comp (words a η)).flip

def firstOb (a : Square K I) (η : V K) :
    (I → K) →ₗ[K] V K →ₗ[K] ((I → K) ⧸ a.toCoefficients.gamma.range) :=
  (a.toCoefficients.gamma.range.mkQ.compRight K).comp (firstWords a η)

abbrev atD (a : Square K I) (η f : V K) := fibre (firstOb a η) f

def readD (a : Square K I) (η : V K) : (I → K) →ₗ[K] V K →ₗ[K] M4 K :=
  (a.toCoefficients.gamma.leftInverse.compRight K).comp (firstWords a η)

variable {d : I → K}

theorem mem_atD : d ∈ atD a η f ↔ ∀ x, f ⬝ᵥ x = 0 → words a η x * d ∈ a.toCoefficients.gamma.range :=
  ⟨fun h x hx => (Submodule.Quotient.mk_eq_zero _).mp (h x hx),
    fun h x hx => (Submodule.Quotient.mk_eq_zero _).mpr (h x hx)⟩

theorem gamma_read (h : d ∈ atD a η f) (hx : f ⬝ᵥ x = 0) :
    a.toCoefficients.gamma (readD a η d x) = words a η x * d := by
  obtain ⟨C,hC⟩ := mem_atD.mp h x hx
  change a.toCoefficients.gamma (a.toCoefficients.gamma.leftInverse (words a η x * d)) = _
  rw [← hC,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.gamma_injective)]

theorem scaled_first_word (c : I → Kˣ) (u : P3 K) :
    word (a.rescale c) η J u * Small.twoScales c d = coordinateScale c (words a η (u ᵥ* J) * d) := by
  rw [word_spec]
  change (a.toCoefficients.rescale c).alpha (vecMulVec η _) * _ = _
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
  exact Small.scaled_mul _ _ _

theorem atD_chart (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f) :
    D3 (a.rescale c) η J = (atD a η f).map (Small.twoScales c).toLinearMap := by
  have scale : (a.rescale c).toCoefficients.gamma =
      (coordinateScale c).toLinearMap.comp a.toCoefficients.gamma := a.toCoefficients.gamma_rescale _
  ext y
  obtain ⟨w,rfl⟩ := (Small.twoScales c).surjective y
  constructor
  · intro h
    refine ⟨w,mem_atD.mpr ?_,rfl⟩
    intro x hx
    obtain ⟨p,rfl⟩ : x ∈ J.vecMulLinear.range := by
      rw [chart_image _ fn _ _ rd.core.hR rd.hf]
      exact hx
    obtain ⟨C,hC⟩ := mem_conductor.mp h (word (a.rescale c) η J p) ⟨p,rfl⟩
    rw [scaled_first_word,scale,LinearMap.comp_apply] at hC
    exact ⟨C,(coordinateScale c).injective hC⟩
  rintro ⟨w',hw',he⟩
  have ww : w' = w := (Small.twoScales c).injective he
  subst w'
  apply mem_conductor.mpr
  rintro _ ⟨p,rfl⟩
  have hx : f ⬝ᵥ (p ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  exact ⟨_,by rw [scaled_first_word,scale,LinearMap.comp_apply,
    gamma_read hw' hx];rfl⟩

theorem chart_read (h : d ∈ atD a η f) (G : Regular (a.rescale c) η J R f)
    (z : D3 (a.rescale c) η J) (hz : Small.twoScales c d = z.val) (p : P3 K) :
    first (a.rescale c) η J z p = readD a η d (p ᵥ* J) := by
  apply (a.rescale c).gamma_injective
  rw [gamma_first,← hz,scaled_first_word]
  have hx : f ⬝ᵥ (p ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero]
  change _ = (a.toCoefficients.rescale c).gamma _
  rw [Coefficients.gamma_rescale,LinearMap.comp_apply,gamma_read h hx]
  rfl

theorem Regular.dims (G : Regular (a.rescale c) η J R f) : finrank K (atD a η f) = 3 := by
  have eq := G.d
  rwa [atD_chart G.fn G.rd,LinearEquiv.finrank_map_eq] at eq

theorem RegularCase.lower [Infinite K] (A : RegularCase a η S) (fn : f ≠ 0) :
    3 ≤ finrank K (atD a η f) := by
  apply fibre_lower (firstOb a η) _ fn
  intro U op ne
  obtain ⟨g,hg,_,c,J,R,G⟩ := A.dense U op ne
  exact ⟨g,hg.1,G.dims.ge⟩

structure ReadBasis (a : Square K I) (η f r s : V K) where
  left : V K →ₗ[K] I → K
  right : V K →ₗ[K] I → K
  mem_left : ∀ x, left x ∈ atD a η f
  mem_right : ∀ x, right x ∈ atD a η f
  fr : f ⬝ᵥ r = 0
  fs : f ⬝ᵥ s = 0
  unit : ∀ x, r ᵥ* readD a η (left x) r + s ᵥ* readD a η (right x) r = x

theorem RegularPoint.read_basis [IsAlgClosed K] (G : RegularPoint (a.rescale c) η J R f u)
    (ind : Independent u v) :
    Nonempty (ReadBasis a η f (u ᵥ* J) (v ᵥ* J)) := by
  let r := u ᵥ* J
  let s := v ᵥ* J
  let D := atD a η f
  let b := a.rescale c
  let L := ((readD a η).flip r).domRestrict D
  let B := ((vecMulBilin K K r).comp L).coprod ((vecMulBilin K K s).comp L)
  have sur : Function.Surjective B := by
    intro x
    obtain ⟨_,⟨y,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩ :=
      Submodule.mem_sup.mp ((G.fill v ind).ge (show x ∈ (⊤ : Submodule K (V K)) from trivial))
    obtain ⟨y',hy,ey⟩ := (atD_chart G.fn G.rd).le y.property
    obtain ⟨z',hz,ez⟩ := (atD_chart G.fn G.rd).le z.property
    refine ⟨(⟨y',hy⟩,⟨z',hz⟩),?_⟩
    have ev : G.op v (Corner.base b η J u z) = s ᵥ* first b η J z u := by
      change G.op v (evalH b η J u (Y b η J z u)) = _
      rw [G.eval_action]
      change v ᵥ* (J * first b η J z u) = _
      rw [vecMul_vecMul]
    change r ᵥ* readD a η y' r + s ᵥ* readD a η z' r =
      Corner.base b η J u y + G.op v (Corner.base b η J u z)
    rw [Corner.base_row y,ev,chart_read hy G.toRegular y ey,chart_read hz G.toRegular z ez]
  obtain ⟨P,e⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  refine ⟨⟨D.subtype.comp ((LinearMap.fst K _ _).comp P),
    D.subtype.comp ((LinearMap.snd K _ _).comp P),
    fun x => (P x).1.property,fun x => (P x).2.property,?_,?_,fun x => DFunLike.congr_fun e x⟩⟩
  · rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero]
  rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero]

theorem Regular.regular_at [IsAlgClosed K] (G : Regular (a.rescale c) η J R f)
    (P : ReadBasis a η f r s) (hu : u ᵥ* J = r) :
    RegularPoint (a.rescale c) η J R f u := by
  subst r
  obtain ⟨v,rfl⟩ : s ∈ J.vecMulLinear.range := by
    rw [chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf]
    exact P.fs
  let b := a.rescale c
  have sub (d) (h : d ∈ atD a η f) (v : P3 K) :
      v ᵥ* J ᵥ* readD a η d (u ᵥ* J) ∈ (evalH b η J u).range := by
    let z : D3 b η J := ⟨_,(atD_chart G.fn G.rd).ge ⟨d,h,rfl⟩⟩
    refine ⟨Y b η J z v,?_⟩
    rw [symY b η J G.rd.core.hη z v u]
    change v ᵥ* (J * first b η J z u) = _
    rw [vecMul_vecMul,chart_read h G z rfl]
  have top : (evalH b η J u).range = ⊤ := by
    apply top_unique
    intro x _
    nth_rw 1 [← P.unit x]
    exact Submodule.add_mem _ (sub _ (P.mem_left x) u) (sub _ (P.mem_right x) v)
  have onto := LinearMap.range_eq_top.mp top
  have dim : finrank K (projected b η J) = finrank K (V K) := G.b.trans (by simp [V])
  have un : u ≠ 0 := by
    obtain ⟨x,xn⟩ := exists_ne (0 : V K)
    obtain ⟨z,rfl⟩ := onto x
    intro e
    exact xn (show u ᵥ* z.val = 0 by rw [e,zero_vecMul])
  exact ⟨G,un,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩

def rightRead (a : Square K I) (η r : V K) (L : V K →ₗ[K] I → K) :
    V K →ₗ[K] End K (V K) :=
  ((vecMulBilin K K r).compRight K).comp ((readD a η).comp L).flip

namespace ReadBasis
variable (P : ReadBasis a η f r s)

def op : V K →ₗ[K] End K (V K) :=
  rightRead a η r P.left + rightRead a η s P.right

theorem op_unit (x : V K) : P.op r x = x := P.unit x

theorem op_chart (G : RegularPoint (a.rescale c) η J R f u)
    (hu : u ᵥ* J = r) (v : P3 K) (x : V K) :
    P.op (v ᵥ* J) x = G.op v x := by
  subst r
  let b := a.rescale c
  have eq (d) (h : d ∈ atD a η f) (p : V K) (hp : f ⬝ᵥ p = 0) :
      G.op v (p ᵥ* readD a η d (u ᵥ* J)) = p ᵥ* readD a η d (v ᵥ* J) := by
    obtain ⟨q,rfl⟩ : p ∈ J.vecMulLinear.range := by
      rw [chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf]; exact hp
    let z : D3 b η J := ⟨_,(atD_chart G.fn G.rd).ge ⟨d,h,rfl⟩⟩
    rw [vecMulLinear_apply,← chart_read h G.toRegular z rfl,← chart_read h G.toRegular z rfl,
      reciprocity b η J G.rd.core.hη z q u,reciprocity b η J G.rd.core.hη z q v,
      vecMul_vecMul,vecMul_vecMul]
    exact G.eval_action _ (Y b η J z q)
  have e := congrArg (G.op v) (P.unit x)
  rw [map_add,eq _ (P.mem_left x) _ P.fr,eq _ (P.mem_right x) _ P.fs] at e
  exact e

theorem commute [IsAlgClosed K] (G : Regular (a.rescale c) η J R f)
    (hx : f ⬝ᵥ x = 0) (hy : f ⬝ᵥ y = 0) (z : V K) :
    P.op x (P.op y z) = P.op y (P.op x z) := by
  have cover (x) (h : f ⬝ᵥ x = 0) : ∃ p, p ᵥ* J = x := by
    suffices x ∈ J.vecMulLinear.range from this
    rw [chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf]; exact h
  obtain ⟨u,hu⟩ := cover r P.fr
  obtain ⟨v,rfl⟩ := cover x hx
  obtain ⟨w,rfl⟩ := cover y hy
  have C := G.regular_at P hu
  simp only [P.op_chart C hu,C.commute v w]

theorem on_pair (hx : f ⬝ᵥ x = 0) : OnPair a η r x (P.op x) := by
  intro z hr hv w
  have sym (d) (h : d ∈ atD a η f) :
      readD a η d x * block a η z r = readD a η d r * block a η z x := by
    rw [a.rotate.exact_formula,a.rotate.exact_formula]
    apply Finset.sum_congr rfl
    intro i _
    change (a.toCoefficients.beta (block a η z r) i * a.toCoefficients.gamma (readD a η d x) i) •
      a.U i = (a.toCoefficients.beta (block a η z x) i *
        a.toCoefficients.gamma (readD a η d r) i) • a.U i
    rw [(recover_block hr).1,(recover_block hv).1,gamma_read h hx,gamma_read h P.fr]
    simp only [Pi.mul_apply]
    congr 1
    ring
  have e := congrArg (fun u : V K => u ᵥ* block a η z x) (P.unit w)
  simp only [add_vecMul,vecMul_vecMul,← sym _ (P.mem_left w),← sym _ (P.mem_right w)] at e
  change (r ᵥ* readD a η (P.left w) x + s ᵥ* readD a η (P.right w) x) ᵥ* _ = _
  rw [add_vecMul,vecMul_vecMul,vecMul_vecMul]
  exact e

end ReadBasis

end
end Length39.Three

#print axioms Length39.Three.ReadBasis.on_pair

