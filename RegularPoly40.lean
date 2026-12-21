module

public import RegularCase40

@[expose] public section

/-! Polynomial dependence along affine lines. These lemmas supply
sections of varying kernels near a point of maximal rank. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Five39
noncomputable section
open Polynomial
variable {K E F G : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [AddCommGroup G] [Module K G]


def Algebraic (A : V K → E) : Prop :=
  ∀ (x y : V K) (ℓ : Dual K E), ∃ p : K[X], ∀ t, p.eval t = ℓ (A (x+t • y))

namespace Algebraic
variable {A B : V K → E}

theorem const (z : E) : Algebraic (fun _ : V K => z) :=
  fun _ _ l => ⟨C (l z),fun _ => eval_C⟩

theorem linear (L : V K →ₗ[K] E) : Algebraic L := by
  intro x y l
  refine ⟨C (l (L x))+X*C (l (L y)),fun t => ?_⟩
  rw [eval_add,eval_C,eval_mul,eval_X,eval_C,map_add,map_smul,map_add,map_smul,smul_eq_mul]

theorem map (a : Algebraic A) (L : E →ₗ[K] F) : Algebraic (fun f => L (A f)) :=
  fun x y l => a x y (l.comp L)

theorem add (a : Algebraic A) (b : Algebraic B) : Algebraic (fun f => A f + B f) := by
  intro x y l
  obtain ⟨p,hp⟩ := a x y l
  obtain ⟨q,hq⟩ := b x y l
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq,map_add]⟩

theorem sub (a : Algebraic A) (b : Algebraic B) : Algebraic (fun f => A f - B f) := by
  intro x y l
  obtain ⟨p,hp⟩ := a x y l
  obtain ⟨q,hq⟩ := b x y l
  exact ⟨p-q,fun t => by rw [eval_sub,hp,hq,map_sub]⟩

theorem smul {p : V K → K} (a : Algebraic p) (b : Algebraic B) :
    Algebraic (fun f => p f • B f) := by
  intro x y l
  obtain ⟨u,hu⟩ := a x y LinearMap.id
  obtain ⟨v,hv⟩ := b x y l
  exact ⟨u*v,fun t => by rw [eval_mul,hu,hv,map_smul];rfl⟩

theorem sum {ι : Type*} [Fintype ι] {H : ι → V K → E}
    (a : ∀ i, Algebraic (H i)) : Algebraic (fun f => ∑ i, H i f) := by
  intro x y l
  choose p hp using fun i => a i x y l
  exact ⟨∑ i, p i,fun t => by rw [eval_finsetSum,map_sum];exact Finset.sum_congr rfl (fun i _ => hp i t)⟩

theorem by_coords [FiniteDimensional K E] (A : V K → E)
    (ok : ∀ l : Dual K E, Algebraic (fun f => l (A f))) : Algebraic A :=
  fun x y l => ok l x y LinearMap.id

theorem scalar (p : V K → K)
    (ok : ∀ x y : V K, ∃ q : K[X], ∀ t, q.eval t = p (x+t • y)) : Algebraic p := by
  intro x y l
  obtain ⟨q,hq⟩ := ok x y
  refine ⟨q*C (l 1),fun t => ?_⟩
  rw [eval_mul,eval_C,hq,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem pair [FiniteDimensional K E] (a : Algebraic A) {B : V K → F} (b : Algebraic B)
    (L : E →ₗ[K] F →ₗ[K] G) : Algebraic (fun f => L (A f) (B f)) := by
  let h := Module.finBasis K E
  have eq (f : V K) :
      (∑ i, h.coord i (A f) • L (h i) (B f)) = L (A f) (B f) := by
    have e := congrArg (L.flip (B f)) (h.sum_repr (A f))
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e
  rw [show (fun f => L (A f) (B f)) =
    (fun f => ∑ i, h.coord i (A f) • L (h i) (B f)) from (funext eq).symm]
  exact sum (H:=fun i f => h.coord i (A f) • L (h i) (B f))
    (fun i => (a.map (h.coord i)).smul (b.map (L (h i))))

theorem apply_map [FiniteDimensional K E] {L : V K → E →ₗ[K] F}
    (a : Algebraic L) (b : Algebraic A) : Algebraic (fun f => L f (A f)) :=
  b.pair a LinearMap.applyₗ

theorem bundled [FiniteDimensional K E] (L : V K → E →ₗ[K] F)
    (a : ∀ x, Algebraic (fun f => L f x)) : Algebraic L := by
  let h := Module.finBasis K E
  let R (i) : F →ₗ[K] E →ₗ[K] F := (LinearMap.lsmul K F).comp (h.coord i) |>.flip
  have eq (f) : (∑ i, R i (L f (h i))) = L f := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    have e := congrArg (L f) (h.sum_repr x)
    rw [map_sum] at e
    simp only [map_smul] at e
    exact e
  rw [show L = (fun f => ∑ i, R i (L f (h i))) from (funext eq).symm]
  exact sum (H:=fun i f => R i (L f (h i))) (fun i => (a (h i)).map (R i))

theorem outside [FiniteDimensional K E] (a : Algebraic A) :
    OpenLine K {f | A f ≠ 0} := by
  intro x hx y
  let h := Module.finBasis K E
  obtain ⟨i,hi⟩ : ∃ i, h.coord i (A x) ≠ 0 := by
    by_contra! zero
    apply hx
    rw [← h.sum_repr (A x)]
    exact Finset.sum_eq_zero fun i _ => show h.coord i (A x) • h i = 0 by rw [zero,zero_smul]
  obtain ⟨p,hp⟩ := a x y (h.coord i)
  have pn : p ≠ 0 := by
    intro e
    apply hi
    simpa [e] using (hp 0).symm
  apply (finite_setOfPred_isRoot pn).subset
  intro t ht
  change p.eval t = 0
  rw [hp,not_not.mp (show ¬ A (x+t • y) ≠ 0 from ht),map_zero]

variable [FiniteDimensional K E]
variable (A : V K → End K E)

def detAt (f : V K) : K :=
  ((LinearMap.toMatrix (Module.finBasis K E) (Module.finBasis K E)) (A f)).det

def adj (f : V K) : End K E :=
  let b := Module.finBasis K E
  Matrix.toLin b b ((LinearMap.toMatrix b b) (A f)).adjugate

theorem id_det (f : V K) (h : A f = LinearMap.id) : detAt A f = 1 := by
  rw [detAt,h,LinearMap.toMatrix_id,Matrix.det_one]

theorem id_adj (f : V K) (h : A f = LinearMap.id) : adj A f = LinearMap.id := by
  simp only [adj,h,LinearMap.toMatrix_id,Matrix.adjugate_one,Matrix.toLin_one]

theorem right (f : V K) (x : E) : A f (adj A f x) = detAt A f • x := by
  let b := Module.finBasis K E
  let M := LinearMap.toMatrix b b (A f)
  have eq := congrArg (Matrix.toLin b b) (Matrix.mul_adjugate M)
  rw [Matrix.toLin_mul b b b,map_smul,Matrix.toLin_one] at eq
  unfold M at eq
  rw [Matrix.toLin_toMatrix] at eq
  exact DFunLike.congr_fun eq x

variable {A}

theorem entries (a : Algebraic A) (x y : V K) :
    ∃ P : Matrix (Fin (finrank K E)) (Fin (finrank K E)) K[X],
      ∀ t, (evalRingHom t).mapMatrix P =
        LinearMap.toMatrix (Module.finBasis K E) (Module.finBasis K E) (A (x+t • y)) := by
  let b := Module.finBasis K E
  choose p hp using fun i j => (a.apply_map (const (b j))) x y (b.coord i)
  refine ⟨Matrix.of p,fun t => ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact hp i j t

theorem determinant (a : Algebraic A) : Algebraic (detAt A) := by
  apply scalar
  intro x y
  obtain ⟨P,hP⟩ := entries a x y
  refine ⟨P.det,fun t => ?_⟩
  change evalRingHom t P.det = _
  rw [RingHom.map_det,hP]
  rfl

theorem adjugate (a : Algebraic A) : Algebraic (adj A) := by
  let b := Module.finBasis K E
  let N := fun f => (LinearMap.toMatrix b b (A f)).adjugate
  have entry (i j) : Algebraic (fun f => N f i j) := by
    apply scalar
    intro x y
    obtain ⟨P,hP⟩ := entries a x y
    refine ⟨P.adjugate i j,fun t => ?_⟩
    change (evalRingHom t).mapMatrix P.adjugate i j = _
    rw [RingHom.map_adjugate,hP]
  apply bundled
  intro z
  have by_i (i) : Algebraic (fun f => (N f *ᵥ b.repr z) i • b i) := by
    apply smul _ (const _)
    exact sum (H:=fun j f => N f i j * b.repr z j)
      (fun j => (entry i j).smul (const _))
  have e : (fun f => adj A f z) = fun f => ∑ i, (N f *ᵥ b.repr z) i • b i :=
    funext fun f => Matrix.toLin_apply b b (N f) z
  rw [e]
  exact sum (H:=fun i f => (N f *ᵥ b.repr z) i • b i) by_i


/-- Retain independent vectors in a moving kernel of constant dimension. -/
theorem sections (T : V K →ₗ[K] E →ₗ[K] F) (f : V K) :
    ∃ U : Set (V K), OpenLine K U ∧ f ∈ U ∧ ∃ P : V K → End K E, Algebraic P ∧
      P f = LinearMap.id ∧ ∀ g ∈ U, finrank K (T f).ker ≤ finrank K (T g).ker →
        ∀ x ∈ (T f).ker, P g x ∈ (T g).ker := by
  obtain ⟨Q,hQ⟩ := (T f).rangeRestrict.exists_rightInverse_of_surjective
    (T f).range_rangeRestrict
  obtain ⟨L,hL⟩ := Q.exists_extend
  have eq (x) : T f (L (T f x)) = T f x := by
    rw [show L (T f x) = Q ((T f).rangeRestrict x) from DFunLike.congr_fun hL ((T f).rangeRestrict x)]
    exact congrArg Subtype.val (DFunLike.congr_fun hQ ((T f).rangeRestrict x))
  let B (g : V K) : End K E := LinearMap.id + L.comp (T g - T f)
  have poly : Algebraic B := by
    apply bundled
    intro x
    exact (const x).add ((((linear T).apply_map (const x)).sub (const _)).map L)
  have id : B f = LinearMap.id := by simp [B]
  refine ⟨_,poly.determinant.outside,id_det B f id |>.trans_ne one_ne_zero,
    adj B,poly.adjugate,id_adj B f id,?_⟩
  intro g hg ge x hx
  have dn : detAt B g ≠ 0 := hg
  have top : Function.Surjective (B g) := by
    intro y
    exact ⟨(detAt B g)⁻¹ • adj B g y,by rw [map_smul,right,inv_smul_smul₀ dn]⟩
  have sub : (T g).ker ≤ ((T f).comp (B g)).ker := by
    intro y hy
    change T f (y + L (T g y - T f y)) = 0
    rw [LinearMap.mem_ker.mp hy,zero_sub,map_neg,map_add,map_neg,eq,add_neg_cancel]
  have size := ((T f).comp (B g)).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr top,Submodule.map_top] at size
  have back := Submodule.eq_of_le_of_finrank_le sub
    (by have := (T f).finrank_range_add_finrank_ker; omega)
  apply back.ge
  rw [LinearMap.mem_ker,LinearMap.comp_apply,right,map_smul,LinearMap.mem_ker.mp hx,smul_zero]

/-- A polynomial identity on a dense set persists throughout its domain. -/
theorem persist {A B : V K → E} (dense : ∀ U : Set (V K), OpenLine K U → U.Nonempty →
    ∃ f ∈ U, A f = B f) (a : Algebraic (A : V K → E)) (b : Algebraic B) :
    ∀ f, A f = B f := by
  intro f
  by_contra h
  obtain ⟨g,hg,e⟩ := dense _ (a.sub b).outside ⟨f,sub_ne_zero.mpr h⟩
  exact hg (sub_eq_zero.mpr e)

end Algebraic
end
end Length39.Three

#print axioms Length39.Three.Algebraic.sections

