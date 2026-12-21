module

public import Multiplicity39
public import CommonHigh39
public import Controlled
public import Direction

@[expose] public section

/-! Generic inverse images of the distinguished column distinguish
all projectively different invertible second factors. -/

namespace Length39.Polar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v p : V K} {R : Module.End K (V K)}
variable {S T : Set (V K)} {n : ℕ}

def Generic (a : Square K I) (η : V K) : Prop :=
  MatrixDirectionGeneric (fun i => (a.V i)⁻¹) η

theorem generic_open [Infinite K] (a : Square K I) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ ∀ η ∈ T, Generic a η := by
  obtain ⟨g,gn,good⟩ := direction_open (fun i => (a.V i)⁻¹)
  obtain ⟨y,hy⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => gn)
  exact ⟨_,polynomial_line g,⟨y,hy ()⟩,good⟩

theorem scale (h : Generic a η) (c : I → Kˣ) : Generic (a.rescale c) η := h

abbrev units (a : Square K I) := {i | IsUnit (a.V i).det}

theorem inj (i : I) (hi : i ∈ units a) : Function.Injective (a.V i).mulVecLin :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hi)

theorem inverse_eq (h : Generic a η) (i j : I) (hi : i ∈ units a) (hj : j ∈ units a)
    (pn : p ≠ 0) (x y : K) (hx : x • ((a.V i)⁻¹ *ᵥ η) = p)
    (hy : y • ((a.V j)⁻¹ *ᵥ η) = p) : ∃ t : K, a.V j = t • a.V i := by
  have xn : x ≠ 0 := fun z => pn (by rw [← hx,z,zero_smul])
  have yn : y ≠ 0 := fun z => pn (by rw [← hy,z,zero_smul])
  have dep (z : V K) (r s) :
      ((x • (a.V i)⁻¹) *ᵥ z) r * ((y • (a.V j)⁻¹) *ᵥ z) s =
      ((x • (a.V i)⁻¹) *ᵥ z) s * ((y • (a.V j)⁻¹) *ᵥ z) r := by
    have base (r s) : ((a.V i)⁻¹ *ᵥ η) r * ((a.V j)⁻¹ *ᵥ η) s =
        ((a.V i)⁻¹ *ᵥ η) s * ((a.V j)⁻¹ *ᵥ η) r := by
      apply mul_left_cancel₀ (mul_ne_zero xn yn)
      rw [mul_mul_mul_comm,mul_mul_mul_comm x y]
      change (x • ((a.V i)⁻¹ *ᵥ η)) r * (y • ((a.V j)⁻¹ *ᵥ η)) s =
        (x • ((a.V i)⁻¹ *ᵥ η)) s * (y • ((a.V j)⁻¹ *ᵥ η)) r
      rw [hx,hy,mul_comm]
    simp only [smul_mulVec,Pi.smul_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,mul_mul_mul_comm x _ y,h _ _ base z r s]
  have eq : x • (a.V i)⁻¹ = y • (a.V j)⁻¹ := by
    by_contra ne
    have col := (common_columns _ _ η p pn (by rw [smul_mulVec,hx])
      (by rw [smul_mulVec,hy]) ne dep).1
    have top : Submodule.span K {p} = ⊤ := by
      apply top_unique
      intro w _
      apply (Submodule.smul_mem_iff _ xn).mp
      apply (mem_matricesInto _ _).mp col
      refine ⟨a.V i *ᵥ w,?_⟩
      rw [vecMulLinear_apply,vecMul_transpose,smul_mulVec,mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hi,one_mulVec]
    have d := finrank_span_singleton (K:=K) pn
    rw [top,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  have e := congrArg (fun A : M4 K => a.V i * A * a.V j) eq
  change a.V i * (x • (a.V i)⁻¹) * a.V j = a.V i * (y • (a.V j)⁻¹) * a.V j at e
  rw [Matrix.mul_smul,Matrix.mul_nonsing_inv _ hi,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_assoc,Matrix.nonsing_inv_mul _ hj,mul_one] at e
  exact ⟨x⁻¹ * y,by rw [mul_smul,← e,inv_smul_smul₀ xn]⟩

end
end Length39.Polar

#print axioms Length39.Polar.inverse_eq

/-! At an invertible label, an injective three-dimensional map
cannot take every value into one line modulo the distinguished
column. At a singular label the same relation holds exactly. -/

namespace Length39.Polar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v p : V K} {R : Module.End K (V K)}
variable {S T : Set (V K)} {n : ℕ}

structure Witness (a : Square K I) (η f u : V K) (R : Module.End K (V K)) : Prop where
  mem : u ∈ coordinateHyperplane f
  nz : u ≠ 0
  inj : Function.Injective (R.domRestrict (coordinateHyperplane f))
  swap : ∀ v ∈ coordinateHyperplane f, ∀ h ∈ coordinateHyperplane η, ∀ i,
    words a η u i * ((h ᵥ* a.V i) ⬝ᵥ R v) =
      words a η v i * ((h ᵥ* a.V i) ⬝ᵥ R u)

namespace Witness
variable (w : Witness a η f u R)
include w

theorem nonzero : R u ≠ 0 := by
  intro e
  exact w.nz (congrArg Subtype.val (w.inj (show R.domRestrict (coordinateHyperplane f)
    ⟨u,w.mem⟩ = R.domRestrict (coordinateHyperplane f) 0 from e.trans (map_zero _).symm)))

theorem defect (v : V K) (hv : v ∈ coordinateHyperplane f) (i : I) :
    words a η u i • (a.V i *ᵥ R v) - words a η v i • (a.V i *ᵥ R u) ∈
      Submodule.span K {η} := by
  rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
  intro h hh
  have hz : h ∈ coordinateHyperplane η := hh _ (Submodule.mem_span_singleton_self _)
  change h ⬝ᵥ (words a η u i • (a.V i *ᵥ R v) - words a η v i • (a.V i *ᵥ R u)) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_mulVec,dotProduct_mulVec,
    smul_eq_mul,smul_eq_mul,sub_eq_zero]
  exact w.swap v hv h hz i

theorem extends_swap (prep : Prepared a η) (v : V K) (hv : v ∈ coordinateHyperplane f)
    (h : V K) (i : I) (hi : i ∉ units a) :
    words a η u i * ((h ᵥ* a.V i) ⬝ᵥ R v) =
      words a η v i * ((h ᵥ* a.V i) ⬝ᵥ R u) := by
  let F := (a.V i).mulVecLin
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (w.defect v hv i)
  have zero : k = 0 := by
    by_contra kn
    have mem : η ∈ F.range := by
      apply (Submodule.smul_mem_iff _ kn).mp
      rw [hk]
      exact F.range.sub_mem (F.range.smul_mem _ ⟨R v,rfl⟩) (F.range.smul_mem _ ⟨R u,rfl⟩)
    exact hi ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (prep.hreg i mem)))
  have eq := congrArg (fun p : V K => h ⬝ᵥ p) hk
  rw [zero,zero_smul,dotProduct_zero,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_mulVec,dotProduct_mulVec,smul_eq_mul,smul_eq_mul] at eq
  exact sub_eq_zero.mp eq.symm

theorem unit_zero (fn : f ≠ 0) (i : I) (hi : i ∈ units a) : words a η u i = 0 := by
  by_contra bad
  let L := Submodule.span K {η} ⊔ Submodule.span K {a.V i *ᵥ R u}
  have upper : finrank K L ≤ 2 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {η}) (Submodule.span K {a.V i *ᵥ R u})
    have d (x : V K) : finrank K (Submodule.span K {x}) ≤ 1 := by
      simpa using finrank_span_le_card (R:=K) {x}
    unfold L
    have d1 := d η
    have d2 := d (a.V i *ᵥ R u)
    omega
  let D := (a.V i).mulVecLin.comp (R.domRestrict (coordinateHyperplane f))
  have sub : D.range ≤ L := by
    rintro _ ⟨v,rfl⟩
    apply (Submodule.smul_mem_iff _ bad).mp
    exact Submodule.mem_sup.mpr ⟨_,w.defect _ v.property i,_,
      Submodule.mem_span_singleton.mpr ⟨words a η v.val i,rfl⟩,sub_add_cancel _ _⟩
  have low := (Submodule.finrank_mono sub).trans upper
  have di : Function.Injective D := fun _ _ e => w.inj (Polar.inj i hi e)
  rw [LinearMap.finrank_range_of_inj di] at low
  exact (show ∀ d : ℕ, d ≤ 2 → d + 1 = 4 → False by intros;omega) _ low (hyper_dim f fn)

theorem inverse [Infinite K] (A : Data a η S n) (hf : f ∈ S) (i : I) (hi : i ∈ units a) :
    ∃ d : K, d • ((a.V i)⁻¹ *ᵥ η) = R u := by
  obtain ⟨v,_,_,_,_,live,_,vf,_⟩ := pair_of_units A.win A.size hf
  have e := w.defect v (show v ∈ coordinateHyperplane f from (dotProduct_comm _ _).trans vf) i
  rw [w.unit_zero (A.win.center f hf).1 i hi,zero_smul,zero_sub,
    Submodule.neg_mem_iff,Submodule.smul_mem_iff _ (live i)] at e
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp e
  refine ⟨d,?_⟩
  rw [← mulVec_smul,hd,mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,one_mulVec]

end Witness

end
end Length39.Polar

#print axioms Length39.Polar.Witness.inverse

/-! Reconstruction puts all alternating matrices on a witness
hyperplane in the span of outputs from invertible second factors.
Two different witness directions cost four dimensions there. -/

namespace Length39.Polar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v p : V K} {R : Module.End K (V K)}
variable {S T : Set (V K)} {n : ℕ}

abbrev spanOut (a : Square K I) := Submodule.span K (a.W '' units a)
def alt (R : Module.End K (V K)) (u v : V K) := vecMulVec (R v) u - vecMulVec (R u) v

theorem formula (a : Square K I) (η h : V K) (unit : h ⬝ᵥ η = 1)
    (x y : V K) : vecMulVec x y =
    ∑ i, (words a η y i * ((h ᵥ* a.V i) ⬝ᵥ x)) • a.W i := by
  have e := a.exact_formula (vecMulVec η y) (vecMulVec x h)
  rw [vecMulVec_mul,vecMul_vecMulVec,unit,one_smul] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  change (words a η y i * trace (a.V i * vecMulVec x h)) • a.W i = _
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ h,dotProduct_mulVec]

theorem Witness.into (w : Witness a η f u R) (prep : Prepared a η)
    (v : V K) (hv : v ∈ coordinateHyperplane f) : alt R u v ∈ spanOut a := by
  obtain ⟨h,hh⟩ := exists_dotProduct_eq_one _ prep.hη
  rw [alt,formula a η h hh,formula a η h hh,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ units a
  · rw [← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  rw [w.extends_swap prep v hv h i hi,sub_self]
  exact Submodule.zero_mem _

theorem Witness.bound [Infinite K] (w : Witness a η f u R) (A : Data a η S n)
    (hf : f ∈ S) (rect : RectBound K 3 33) (gen : Generic a η)
    (i : I) (hi : i ∈ units a) : finrank K (spanOut a) ≤ 3 := by
  have nn := A.win.prep.hn
  have rot : a.rotate.toCoefficients.NonzeroTerms :=
    fun j => ⟨(nn j).2.1,(nn j).2.2,(nn j).1⟩
  apply (a.rotate.rotate.finrank_span_coefficients_le_ncard (units a)).trans
  apply proportional_three a.rotate rect rot A.size _ (a.V i)
  intro j hj
  obtain ⟨x,hx⟩ := w.inverse A hf i hi
  obtain ⟨y,hy⟩ := w.inverse A hf j hj
  exact inverse_eq gen i j hi hj w.nonzero x y hx hy

def extract (L : Submodule K (V K)) (s : V K) : M4 K →ₗ[K] (V K ⧸ L) :=
  L.mkQ.comp ((mulVecBilin K K).flip s)

theorem extract_alt (L : Submodule K (V K)) (s : V K) (into : R u ∈ L) (v : V K) :
    extract L s (alt R u v) = (s ⬝ᵥ u) • L.mkQ (R v) := by
  change L.mkQ ((vecMulVec (R v) u - vecMulVec (R u) v) *ᵥ s) = _
  rw [sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
    map_sub,map_smul,map_smul,show L.mkQ (R u) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr into,
    smul_zero,sub_zero,dotProduct_comm]

theorem Witness.two (w : Witness a η f u R) (fn : f ≠ 0)
    (L : Submodule K (V K)) (dim : finrank K L = 1) (into : R u ∈ L)
    (s : V K) (unit : s ⬝ᵥ u = 1) (W : Submodule K (M4 K))
    (all : ∀ v ∈ coordinateHyperplane f, alt R u v ∈ W) :
    2 ≤ finrank K (W.map (extract L s)) := by
  let P := (R.domRestrict (coordinateHyperplane f)).range
  have sub : P.map L.mkQ ≤ W.map (extract L s) := by
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨_,all v.val v.property,by rw [extract_alt L s into,unit,one_smul];rfl⟩
  have eq := count_kernel L.mkQ P
  have three : finrank K P = 3 := by
    rw [show P = (R.domRestrict (coordinateHyperplane f)).range from rfl,LinearMap.finrank_range_of_inj w.inj]
    exact Nat.add_right_cancel (hyper_dim f fn)
  have low := Submodule.finrank_mono sub
  rw [Submodule.ker_mkQ,three] at eq
  have small : finrank K ↥(P ⊓ L : Submodule K (V K)) ≤ 1 :=
    (Submodule.finrank_mono inf_le_right).trans_eq dim
  exact (show ∀ a b c : ℕ, a+b=3 → a≤c → b≤1 → 2≤c by intros;omega) _ _ _ eq low small

end
end Length39.Polar

#print axioms Length39.Polar.Witness.two

/-! Two distinct center hyperplanes force at least four output
dimensions on a set of at most three labels. -/

namespace Length39.Polar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v p : V K} {R : Module.End K (V K)}
variable {S T : Set (V K)} {n : ℕ}

variable [Infinite K]

theorem impossible (A : Data a η S n) (rect : RectBound K 3 33)
    (gen : Generic a η) (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty)
    (all : ∀ f ∈ T, ∃ u ∈ coordinateHyperplane f, u ≠ 0 ∧ ∃ R : Module.End K (V K),
      Function.Injective (R.domRestrict (coordinateHyperplane f)) ∧
      ∀ v ∈ coordinateHyperplane f, ∀ h ∈ coordinateHyperplane η, ∀ i,
        words a η u i * ((h ᵥ* a.V i) ⬝ᵥ R v) =
          words a η v i * ((h ᵥ* a.V i) ⬝ᵥ R u)) : False := by
  have joint := meet_open S T A.win.line op A.win.live ne
  obtain ⟨f,hf,tf⟩ := (show (S ∩ T).Nonempty from joint)
  obtain ⟨u,hu,un,R,ri,sw⟩ := all _ tf
  have w : Witness a η f u R := ⟨hu,un,ri,sw⟩
  let L := Submodule.span K {R u}
  have dim : finrank K L = 1 := finrank_span_singleton w.nonzero
  have mem : R u ∈ L := Submodule.mem_span_singleton_self _
  have op' := A.win.line.inter op
  have hn : coordinateHyperplane u ≠ ⊤ := by
    intro e
    have d := hyper_dim u un
    rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    omega
  obtain ⟨g,⟨hg,tg⟩,away⟩ := op'.avoid joint (fun _ : Unit => coordinateHyperplane u) (fun _ => hn)
  have gu : g ⬝ᵥ u ≠ 0 := by rw [dotProduct_comm];exact away ()
  let s := (g ⬝ᵥ u)⁻¹ • g
  have su : s ⬝ᵥ u = 1 := by rw [show s = (g ⬝ᵥ u)⁻¹ • g from rfl,
    smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ gu]
  let W := spanOut a
  have two := w.two (A.win.center f hf).1 L dim mem s su W (w.into A.win.prep)
  have wide := two.trans (Submodule.finrank_map_le _ _)
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr (show units a ≠ ∅ by
    intro e
    change 2 ≤ finrank K (spanOut a) at wide
    rw [spanOut,e,Set.image_empty,Submodule.span_empty,finrank_bot] at wide
    omega)
  have small : finrank K W ≤ 3 := w.bound A hf rect gen _ hi
  obtain ⟨v,hv,vn,Q,qi,qw⟩ := all _ tg
  have z : Witness a η g v Q := ⟨hv,vn,qi,qw⟩
  have inL : Q v ∈ L := by
    obtain ⟨x,hx⟩ := w.inverse A hf i hi
    obtain ⟨y,hy⟩ := z.inverse A hg i hi
    have xn : x ≠ 0 := fun e => w.nonzero (by rw [← hx,e,zero_smul])
    rw [← hy]
    exact L.smul_mem y ((Submodule.smul_mem_iff _ xn).mp (hx.symm ▸ mem))
  have sv : s ⬝ᵥ v = 0 := by
    rw [show s = (g ⬝ᵥ u)⁻¹ • g from rfl,smul_dotProduct,show g ⬝ᵥ v = 0 from hv,smul_zero]
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ vn
  have other := z.two (A.win.center g hg).1 L dim inL t ht (W ⊓ (extract L s).ker)
    (fun p hp => ⟨z.into A.win.prep p hp,
      LinearMap.mem_ker.mpr (by rw [extract_alt L s inL,sv,zero_smul])⟩)
  have low := other.trans (Submodule.finrank_map_le _ _)
  have high := (Nat.add_le_add two low).trans_eq (count_kernel (extract L s) W)
  exact (by decide : ¬ (2:ℕ)+2 ≤ 3) (high.trans small)

end
end Length39.Polar

#print axioms Length39.Polar.impossible
