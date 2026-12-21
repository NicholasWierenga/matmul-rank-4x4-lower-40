module

public import FirstPoint40
public import FirstLift40
public import Commuting40
public import SimpleRows40

@[expose] public section

/-! A fixed five-dimensional defect would allow at most one independent
component not on a single multiplier class. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace FirstFlags
open High39.Growth

theorem crossed {D : Submodule K (I → K)} (sub : D ≤ a.toCoefficients.gamma.range)
    (rank : ∀ i, active D i → (a.U i).rank ≤ 1) :
    4 * finrank K D ≤ Fintype.card I := by
  classical
  let G := {i | active D i}
  have inc : D ≤ a.reflect.toCoefficients.beta.range := by
    intro y hy
    obtain ⟨B,rfl⟩ := sub hy
    refine ⟨B.transpose,?_⟩
    funext i
    change trace ((a.W i).transpose * B.transpose) = trace (a.W i * B)
    rw [← transpose_mul,trace_transpose,Matrix.trace_mul_comm]
  apply (Four.crossed_section (a:=a.reflect) inc G ?_ ?_).trans
    ((Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card)
  · intro b hb i hi
    exact by_contra fun e => hi ⟨b,hb,e⟩
  intro i hi
  change (a.U i).transpose.rank ≤ 1
  rw [rank_transpose]
  exact rank i hi

theorem no_lift [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (L : Submodule K (I → K)) (base : outputs a ≤ L)
    (orth : L ≤ coordinateOrthogonal (B0 a η))
    (low : finrank K L ≤ 21) (big : 20 ≤ finrank K (conductor L (Rank344.M a η))) :
    False := by
  let M := Rank344.M a η
  let E := M * conductor L M
  have sub : E ≤ L := mul_conductor_le _ _
  have le := Submodule.finrank_mono sub
  have ge := Submodule.finrank_mono (show conductor L M ≤ E from
    le_mul_of_one_mem M _ A.win.prep.h1)
  change 20 ≤ finrank K (conductor L M) at big
  have ne : E ≠ L := by
    intro e
    obtain ⟨f,hf⟩ := A.win.live
    obtain ⟨r,rn,_,cases⟩ := Length39.exception (N:=L) A.win.prep A.size
      (A.win.center f hf).1 (by change finrank K E ≤ finrank K (conductor L M) + 1;omega)
    apply rn
    apply words_injective a η A.win.prep.hη
    rw [map_zero]
    funext i
    rcases cases i with same|off
    · exact False.elim (no_block A rect base orth i (by rw [← e];exact same))
    exact off i (mem_coordinateComponent_self E i)
  have proper := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub ne)
  let D := E ⊓ outputs a
  have rank (i : I) (h : active D i) : (a.U i).rank ≤ 1 := by
    apply active_rank A rect (sub.trans orth) i
    · apply class_of_rank A.win.prep.h1
      apply (saturated_component_restriction_finrank_le M L A.win.prep.h1 i).trans
      change finrank K E - finrank K (conductor L M) + 1 ≤ 1
      omega
    obtain ⟨y,hy,yn⟩ := h
    exact ⟨y,hy.1,yn⟩
  have cap := crossed (a:=a) (D:=D) inf_le_right rank
  rw [A.size] at cap
  have sz := Submodule.finrank_sup_add_finrank_inf_eq E (outputs a)
  have lim := Submodule.finrank_mono (show E ⊔ outputs a ≤ L from sup_le sub base)
  have dn : finrank K (outputs a) = 16 := by rw [outputs,a.finrank_range_gamma,Fintype.card_fin]
  unfold D at cap
  omega

theorem small_some [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (zero : finrank K (Rank344.D a η) = 0) :
    ∃ f ∈ S, finrank K (fibre (diff a η) f) ≤ 4 := by
  by_contra! high
  obtain ⟨W,v,m,op,ne,F⟩ := uniform_first A zero high
  obtain ⟨L,base,orth,d,h⟩ := lift_rigid A.win.prep op ne F
  exact no_lift A rect L base orth d h

theorem dual_small [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (zero : finrank K (Rank344.D a η) = 0) :
    finrank K (dualTest a η).ker ≤ 15 := by
  obtain ⟨f,hf,dim⟩ := small_some A rect zero
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.win.center f hf
  rw [← same_dual c]
  apply Three.small_dual rect rd A.size
  rw [diff_fibre c fn rd,LinearEquiv.finrank_map_eq]
  exact dim

end FirstFlags
end
end Length39
#print axioms Length39.FirstFlags.small_some
#print axioms Length39.FirstFlags.dual_small

/-! A nonzero full first conductor gives a common trilinear form
compatible with all full physical column maps. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Cubic
variable (a : Square K I) (η : V K)

def matrix (d : Rank344.D a η) : V K →ₗ[K] M4 K :=
  a.toCoefficients.gamma.leftInverse.comp ((LinearMap.mulRight K d.val).comp (words a η))

theorem evaluate (d : Rank344.D a η) (u : V K) :
    a.toCoefficients.gamma (matrix a η d u) = words a η u * d.val := by
  have hm : words a η u * d.val ∈ a.toCoefficients.gamma.range :=
    mem_conductor.mp d.property _ (words_mem a η u)
  obtain ⟨C,hC⟩ := hm
  change a.toCoefficients.gamma (a.toCoefficients.gamma.leftInverse (words a η u * d.val)) = _
  rw [← hC,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.gamma_injective)]

theorem symmetric (hη : η ≠ 0) (d : Rank344.D a η) (u v : V K) :
    u ᵥ* matrix a η d v = v ᵥ* matrix a η d u := by
  apply hyperplaneInput_injective η hη
  apply Subtype.ext
  rw [hyperplaneInput_val,hyperplaneInput_val,← vecMulVec_mul η u,← vecMulVec_mul η v]
  rw [a.rotate.rotate.exact_formula, a.rotate.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.gamma (matrix a η d v) i * words a η u i) • a.V i =
    (a.toCoefficients.gamma (matrix a η d u) i * words a η v i) • a.V i
  rw [evaluate,evaluate,Pi.mul_apply,Pi.mul_apply]
  congr 1
  ring

theorem exchange (d : Rank344.D a η) (z : fullZ a η) (u v : V K) :
    matrix a η d u * realize a η z v = matrix a η d v * realize a η z u := by
  rw [a.rotate.exact_formula, a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (realize a η z v) i *
    a.toCoefficients.gamma (matrix a η d u) i) • a.U i =
    (a.toCoefficients.beta (realize a η z u) i *
    a.toCoefficients.gamma (matrix a η d v) i) • a.U i
  simp only [beta_realize,evaluate,Pi.mul_apply]
  congr 1
  ring

variable {a η}
theorem radical [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (d : Rank344.D a η) (dn : d ≠ 0) :
    finrank K (matrix a η d).ker ≤ 1 := by
  let C := matrix a η d
  have hi := rows_inj J R rd.core.hR
  have nz := Small.projected_nozero a η J rect rd.nonzero rd.core.hη
    rd.core.hgen hi rd.core.hg rd.core.h1 hr.le
  have inj : Function.Injective (C.comp J.vecMulLinear) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have h := evaluate a η d (J.vecMulLinear u)
    change matrix a η d (J.vecMulLinear u) = 0 at hu
    rw [hu,map_zero] at h
    have hw : word a η J u = 0 :=
      (nz _ ⟨u,rfl⟩ _ (Small.full_word_restricted a η J d.property) h.symm).resolve_right
        (fun e => dn (Subtype.ext e))
    exact word_injective a η J rd.core.hη hi (hw.trans (map_zero _).symm)
  have sub := Submodule.finrank_mono (LinearMap.range_comp_le_range J.vecMulLinear C)
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (P3 K) = 3 by simp [P3]] at sub
  have size := C.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at size
  change finrank K C.ker ≤ 1
  omega

abbrev TestPair (a : Square K I) (η : V K) := fullZ a η × V K

def act (z : TestPair a η) : End K (V K) where
  toFun u := realize a η z.1 u *ᵥ z.2
  map_add' := by intros;rw [map_add,add_mulVec]
  map_smul' := by intros;rw [map_smul,smul_mulVec];rfl

theorem act_equiv (d : Rank344.D a η) (i : TestPair a η) (u v : V K) :
    matrix a η d u *ᵥ act i v = matrix a η d v *ᵥ act i u := by
  change matrix a η d u *ᵥ (realize a η i.1 v *ᵥ i.2) =
    matrix a η d v *ᵥ (realize a η i.1 u *ᵥ i.2)
  rw [mulVec_mulVec,mulVec_mulVec,exchange]

theorem common [IsAlgClosed K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (d : Rank344.D a η) (dn : d ≠ 0)
    (j : TestPair a η) (inj : Function.Injective (act j)) :
    ∃ x : V K, x ≠ 0 ∧ ∀ i : TestPair a η, ∃ c : K, act i x = c • act j x := by
  let B := act j
  let A := fun i : TestPair a η => B.leftInverse.comp (act i)
  have eq (i) (x) : B (A i x) = act i x := by
    obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp inj (act i x)
    unfold A B
    rw [LinearMap.comp_apply,← hy,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  have move (i) (x y) : matrix a η d (A i x) *ᵥ B y = matrix a η d x *ᵥ B (A i y) := by
    rw [eq,show B = act j from rfl,act_equiv d j]
    rw [show act j (A i x) = act i x from eq i x,act_equiv d i]
  obtain ⟨x,xn,e⟩ := central A B (LinearMap.injective_iff_surjective.mp inj)
    (matrix a η d) (radical rect rd hr d dn) (symmetric a η rd.core.hη d) move
  refine ⟨x,xn,fun i => ?_⟩
  obtain ⟨c,hc⟩ := e i
  exact ⟨c,(eq i x).symm.trans (by rw [hc,map_smul])⟩

theorem vanishing [IsAlgClosed K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (high : 4 ≤ finrank K (fullZ a η))
    (j : TestPair a η) (inj : Function.Injective (act j)) :
    finrank K (Rank344.D a η) = 0 := by
  rw [Submodule.finrank_eq_zero]
  by_contra bad
  obtain ⟨w,hw,wn⟩ := (Submodule.ne_bot_iff _).mp bad
  obtain ⟨v,vn,h⟩ := common rect rd hr ⟨w,hw⟩ (fun e => wn (congrArg Subtype.val e)) j inj
  have nz : act j v ≠ 0 := fun e => vn (inj (e.trans (map_zero _).symm))
  let H := coordinateHyperplane (act j v)
  have size : finrank K H + 1 = 4 := hyper_dim _ nz
  have sub : H ≤ (response a η v).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    funext k
    obtain ⟨c,hc⟩ := h (z,Pi.single k 1)
    change realize a η z v *ᵥ Pi.single k 1 = c • act j v at hc
    have e := congrArg (fun y : V K => x ⬝ᵥ y) hc
    change x ⬝ᵥ (realize a η z v *ᵥ Pi.single k 1) = x ⬝ᵥ (c • act j v) at e
    rw [dotProduct_mulVec,dotProduct_single,mul_one,dotProduct_smul,dotProduct_comm x,
      show act j v ⬝ᵥ x = 0 from hx,smul_zero] at e
    exact e
  have lo := response_two (as_prepared rd) high v vn
  have eq := (response a η v).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at eq
  have hi := (Nat.add_le_add lo (Submodule.finrank_mono sub)).trans_eq eq
  omega

end Cubic
end
end Length39
#print axioms Length39.Cubic.vanishing

/-! Five full words cannot be realized with at most three physical column
maps. The pure table produces an isomorphism. Its compatible cubic forces
vanishing of the full first conductor, hence a small generic first conductor. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Cubic
open High39.Growth

theorem pure_invertible (p : Prepared a η)
    (h : coordinateHyperplane η) (hn : h ≠ 0) (φ : Dual K (planeValues a η)) (pn : φ ≠ 0)
    (z : fullZ a η) (eq : fullTable a η z = onlyRow a η h φ) :
    ∃ j : TestPair a η, Function.Injective (act j) := by
  have h0 : h.val ≠ 0 := fun e => hn (Subtype.ext e)
  obtain ⟨θ,hθ⟩ := exists_dotProduct_eq_one _ h0
  have zn : z ≠ 0 := by
    intro e
    rw [e,map_zero] at eq
    apply pn
    apply pure_inj (K:=K) (Y:=planeValues a η) hn
    rw [map_zero]
    exact eq.symm
  refine ⟨(z,θ),(injective_iff_map_eq_zero _).mpr ?_⟩
  intro u hu
  by_contra un
  change realize a η z u *ᵥ θ = 0 at hu
  have vanish (x : V K) : x ᵥ* realize a η z u = 0 := by
    have e := table_read z u x
    rw [eq] at e
    change φ (normalizedRead a η u x) • h.val = _ at e
    have ez : (x ᵥ* realize a η z u) ⬝ᵥ θ = 0 := by
      rw [← dotProduct_mulVec,hu,dotProduct_zero]
    rw [← e,smul_dotProduct,dotProduct_comm,hθ,smul_eq_mul,mul_one] at ez
    rw [← e,ez,zero_smul]
  apply zn
  apply table_detect p un
  rw [table_realize]
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  exact LinearMap.ext vanish

omit [Fintype I] in
theorem pure_small [IsAlgClosed K] {Y F : Type*}
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (df : finrank K F = 3) (dy : finrank K Y ≤ 3)
    (H : Submodule K (Y →ₗ[K] F)) (dh : finrank K H = 5) :
    ∃ h : F, h ≠ 0 ∧ ∃ φ : Dual K Y, φ ≠ 0 ∧ pure K Y F h φ ∈ H := by
  by_cases small : finrank K Y ≤ 2
  · exact Three.rank_one_table (K:=K) (F:=F) (Y:=Y) df H (by omega) (by omega)
  have d : finrank K (Dual K Y) = 3 := by rw [Subspace.dual_finrank_eq];omega
  let T := (H.mkQ.compRight K).comp (pure K Y F)
  have cap : finrank K ((Y →ₗ[K] F) ⧸ H) ≤ 4 := by
    rw [Submodule.finrank_quotient,Module.finrank_linearMap,df]
    omega
  obtain ⟨h,hn,φ,pn,e⟩ := rank_drop df d cap T
  exact ⟨h,hn,φ,pn,(Submodule.Quotient.mk_eq_zero H).mp e⟩

theorem five_contains [IsAlgClosed K] (p : Prepared a η)
    (full : finrank K (fullZ a η) = 5) (low : finrank K (planeValues a η) ≤ 3) :
    ∃ h : coordinateHyperplane η, h ≠ 0 ∧ ∃ φ : Dual K (planeValues a η), φ ≠ 0 ∧
      ∃ z : fullZ a η, fullTable a η z = onlyRow a η h φ := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have df : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim _ p.hη)
  exact pure_small (K:=K) (Y:=planeValues a η) (F:=coordinateHyperplane η)
    df low (fullTable a η).range ((LinearMap.finrank_range_of_inj (table_inj p)).trans full)

theorem act_rescale (c : I → Kˣ) (hn : η ≠ 0) (i : TestPair a η) :
    ∃ j : TestPair (a.rescale c) η, act j = act i := by
  have mem : coordinateScale c i.1.val ∈ fullZ (a.rescale c) η := by
    apply (fullZ_iff _ _ hn _).mpr
    intro v
    change words (a.rescale c) η v * coordinateScale c i.1.val ∈ B0 a η
    rw [rescale_product]
    exact (fullZ_iff _ _ hn _).mp i.1.property v
  let z : fullZ (a.rescale c) η := ⟨_,mem⟩
  refine ⟨(z,i.2),LinearMap.ext fun v => ?_⟩
  have eq : realize (a.rescale c) η z v = realize a η i.1 v := by
    apply a.beta_injective
    exact (beta_realize (a.rescale c) η z v).trans
      ((rescale_product a η c v i.1.val).trans (beta_realize a η i.1 v).symm)
  exact congrArg (fun M : M4 K => M *ᵥ i.2) eq

theorem exclude_pure [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33)
    (high : 4 ≤ finrank K (fullZ a η))
    (h : coordinateHyperplane η) (hn : h ≠ 0) (φ : Dual K (planeValues a η)) (pn : φ ≠ 0)
    (z : fullZ a η) (eq : fullTable a η z = onlyRow a η h φ) : False := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := A.win.center f hf
  obtain ⟨i,inj⟩ := pure_invertible A.win.prep h hn φ pn z eq
  obtain ⟨j,hj⟩ := act_rescale c A.win.prep.hη i
  have d : 4 ≤ finrank K (fullZ (a.rescale c) η) := by
    rw [full_dim_rescale a η A.win.prep.hη c]; exact high
  have zero := vanishing rect rd A.size d j (by rw [hj]; exact inj)
  rw [Small.first_dim_scale] at zero
  let P : Decomposable a η := ⟨A.win.prep,A.size,rd.av,
    FirstFlags.dual_small A rect zero,h,hn,φ,pn,z,eq⟩
  exact P.exchange.impossible

end Cubic

theorem no_five_three [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 5) (low : finrank K (planeValues a η) ≤ 3) : False := by
  obtain ⟨h,hn,φ,pn,z,eq⟩ := Cubic.five_contains A.win.prep full low
  exact Cubic.exclude_pure A rect (by omega) h hn φ pn z eq

end
end Length39
#print axioms Length39.no_five_three
