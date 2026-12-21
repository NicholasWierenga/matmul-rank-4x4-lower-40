module

public import NoFlatWide40
public import WideSingular40
public import CodeSupport40
public import SecondAll40

@[expose] public section

/-! No extension by a single word of a fixed-row test space
can have four independent full conductor words. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


structure Input (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 4
  rect : RectBound K 3 33

def test (a : Square K I) (b : V K) : V K →ₗ[K] I → K :=
  a.toCoefficients.gamma.comp ((vecMulVecBilin K K).flip b)

abbrev code (a : Square K I) (b : V K) := (test a b).range

theorem test_inj (a : Square K I) (bn : b ≠ 0) : Function.Injective (test a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have e : vecMulVec p b = 0 := a.gamma_injective
    (hp.trans (map_zero a.toCoefficients.gamma).symm)
  exact ((outerProduct_eq_zero_iff _ _).mp e).resolve_right bn

theorem four (a : Square K I) (bn : b ≠ 0) : finrank K (code a b) = 4 := by
  rw [code,LinearMap.finrank_range_of_inj (test_inj _ bn)];simp [V]

theorem more (bn : b ≠ 0) (base : code a b ≤ L) (small : finrank K L ≤ 5)
    (h : finrank K (coordinateSection K (code a b) G) ≤ n) :
    finrank K (coordinateSection K L G) ≤ n+1 := by
  let N := code a b
  let P := coordinateSection K L G
  have sub : N ⊔ P ≤ L := sup_le base (fun _ hx => (mem_coordinateSection.mp hx).1)
  have le : N ⊓ P ≤ coordinateSection K N G :=
    fun _ hx => mem_coordinateSection.mpr ⟨hx.1,(mem_coordinateSection.mp hx.2).2⟩
  have hi := (Submodule.finrank_mono sub).trans small
  have lo := (Submodule.finrank_mono le).trans h
  have eq := Submodule.finrank_sup_add_finrank_inf_eq N P
  rw [show finrank K N = 4 from four a bn] at eq
  change finrank K P ≤ n+1
  omega

theorem single (a : Square K I) (b : V K) (G : Set I) :
    finrank K (coordinateSection K (code a b) G) ≤
      finrank K (a.toCoefficients.supportedTests G) := by
  have sub : coordinateSection K (code a b) G ≤
      (a.toCoefficients.supportedTests G).map a.toCoefficients.gamma := by
    intro x hx
    obtain ⟨⟨p,rfl⟩,zero⟩ := mem_coordinateSection.mp hx
    exact ⟨vecMulVec p b,(Coefficients.mem_supportedTests _ _ _).mpr zero,rfl⟩
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)

theorem no_two [Infinite K] (B : Input a η S) (bn : b ≠ 0)
    (same : High39.Last.Class a η G) (other : High39.Last.Class a η J) :
    finrank K (coordinateSection K (code a b) (G ∪ J)) ≤ 0 := by
  have size (T : Set I) (h : High39.Last.Class a η T) : T.ncard ≤ 3 := by
    rcases T.eq_empty_or_nonempty with e|⟨i,hi⟩
    · rw [e,Set.ncard_empty];decide
    exact Four.small_class B.rect B.data i hi (fun j hj v => h _ hi _ hj _ (words_mem _ _ _))
  apply le_of_eq
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨⟨p,rfl⟩,zero⟩ := mem_coordinateSection.mp hx
  change test a b p = 0
  by_contra nz
  have pn : p ≠ 0 := fun e => nz (e.symm ▸ map_zero _)
  have cap := size G same
  have hi := size J other
  have lo := (simple_six B.data B.rect pn bn zero).trans (Set.ncard_union_le G J)
  obtain ⟨i,hi'⟩ := (Set.ncard_pos (Set.toFinite J)).mp (by omega)
  obtain eq|few := Four.split other B.rect B.data.win.prep B.data.size i hi'
  · have cost := outside_cost B.data B.rect bn zero (thrown_le pn eq)
    have d := thrown_le pn eq
    omega
  omega

theorem unique [Infinite K] (B : Input a η S) (bn : b ≠ 0)
    (base : code a b ≤ L) (small : finrank K L ≤ 5)
    (sub : E ≤ L) {i j : I}
    (hi : High39.Last.Class a η (coordinateComponent E i))
    (hj : High39.Last.Class a η (coordinateComponent E j))
    (ai : active E i) (aj : active E j) : j ∈ coordinateComponent E i := by
  let G := coordinateComponent E i
  let J := coordinateComponent E j
  let P := coordinateSection K L (G ∪ J)
  have dim : finrank K P ≤ 1 := more bn base small (no_two B bn hi hj)
  obtain ⟨x,hx,nx⟩ := ai
  obtain ⟨y,hy,ny⟩ := aj
  let p := coordinateProjection K G x
  let q := coordinateProjection K J y
  have pi : p i = x i := by unfold p G;rw [coordinateProjection_apply,Set.indicator_of_mem (mem_coordinateComponent_self E i)]
  have qj : q j = y j := by unfold q J;rw [coordinateProjection_apply,Set.indicator_of_mem (mem_coordinateComponent_self E j)]
  have hp : p ∈ P := mem_coordinateSection.mpr
    ⟨sub (coordinateComponent_stable E i x hx),fun k hk =>
      by unfold p;rw [coordinateProjection_apply,Set.indicator_of_notMem (show k ∉ G from fun h => hk (Or.inl h))]⟩
  have hq : q ∈ P := mem_coordinateSection.mpr
    ⟨sub (coordinateComponent_stable E j y hy),fun k hk =>
      by unfold q;rw [coordinateProjection_apply,Set.indicator_of_notMem (show k ∉ J from fun h => hk (Or.inr h))]⟩
  have nz : p ≠ 0 := fun e => nx (pi.symm.trans (congrFun e i))
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hp)
    (dim.trans_eq (finrank_span_singleton nz).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge hq)
  by_contra bad
  have pj : p j = 0 := by unfold p G;rw [coordinateProjection_apply,Set.indicator_of_notMem bad]
  rw [← hc,Pi.smul_apply,pj,smul_zero] at qj
  exact ny qj.symm

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.unique

/-! At most one ordinary component and one exceptional component
can be active. They cost at most one and two dimensions respectively. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


theorem no_extension [Infinite K] (B : Input a η S) (bn : b ≠ 0)
    (base : code a b ≤ L) (small : finrank K L ≤ 5)
    (high : 4 ≤ finrank K (conductor L (Rank344.M a η))) : False := by
  let M := Rank344.M a η
  let E := M * conductor L M
  have sub : E ≤ L := mul_conductor_le _ _
  have top := (Submodule.finrank_mono sub).trans small
  have big : 4 ≤ finrank K E :=
    high.trans (Submodule.finrank_mono (le_mul_of_one_mem _ _ B.data.win.prep.h1))
  have growth : finrank K E ≤ finrank K (conductor L M) + 1 := by
    change 4 ≤ finrank K (conductor L M) at high
    omega
  obtain ⟨f,hf⟩ := B.data.win.live
  obtain ⟨v,vn,fv,side⟩ := exception B.data.win.prep B.data.size
    (B.data.win.center _ hf).1 growth
  let Z := ZeroSet a η v
  let N := coordinateSection K L Z
  have d : finrank K N ≤ 2 := more bn base small
    ((single a b Z).trans (Four.row_supported_one B.rect B.data hf
      ⟨v,fv⟩ (fun h => vn (congrArg Subtype.val h))))
  have out : ¬ E ≤ N := fun h => (by decide : ¬(4:ℕ) ≤ 2) (big.trans ((Submodule.finrank_mono h).trans d))
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp out
  have live : ∃ i ∉ Z, x i ≠ 0 := by
    by_contra! none
    exact nx (mem_coordinateSection.mpr ⟨sub hx,none⟩)
  obtain ⟨i,zi,xi⟩ := live
  let G := coordinateComponent E i
  have ordinary (j : I) (hj : j ∉ Z) : High39.Last.Class a η (coordinateComponent E j) :=
    (side j).resolve_right (fun dead => hj (dead _ (mem_coordinateComponent_self _ _)))
  let P := coordinateSection K L G
  have hp : finrank K P ≤ 1 := by
    have p := more bn base small (no_two B bn (ordinary i zi) (ordinary i zi))
    rw [Set.union_self] at p
    exact p
  have le : E ≤ P ⊔ N := by
    intro y hy
    let z := coordinateProjection K G y
    have hz : z ∈ E := coordinateComponent_stable E i _ hy
    have p : z ∈ P := mem_coordinateSection.mpr ⟨sub hz,by
      intro j hj
      unfold z
      rw [coordinateProjection_apply,Set.indicator_of_notMem hj]⟩
    have q : y - z ∈ N := by
      refine mem_coordinateSection.mpr ⟨L.sub_mem (sub hy) (sub hz),?_⟩
      intro j hj
      unfold z
      rw [Pi.sub_apply,coordinateProjection_apply]
      by_cases mem : j ∈ G
      · rw [Set.indicator_of_mem mem,sub_self]
      have zero : y j = 0 := by_contra (fun yn => mem
        (unique B bn base small sub (ordinary i zi) (ordinary j hj) ⟨x,hx,xi⟩ ⟨y,hy,yn⟩))
      rw [Set.indicator_of_notMem mem,zero,sub_zero]
    exact Submodule.mem_sup.mpr ⟨z,p,_,q,add_sub_cancel _ _⟩
  have c := big.trans (Submodule.finrank_mono le)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq P N
  omega

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.no_extension

/-! Three independent centers through a live row have space for at
most four residual tensors. Distinct value lines would require five. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


section
variable {Y : Type*} [AddCommGroup Y] [Module K Y]
    {W : Submodule K (V K →ₗ[K] Y)} [FiniteDimensional K Y]
    {u v w : V K} {x y z : Y}
omit [Fintype I] [FiniteDimensional K Y] in
theorem lines (zn : z ≠ 0) (xz : z ∈ Submodule.span K {x}) (yz : z ∈ Submodule.span K {y}) :
    y ∈ Submodule.span K {x} := by
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp yz
  have cn : c ≠ 0 := fun h => zn (by rw [← e,h,zero_smul])
  apply (Submodule.smul_mem_iff _ cn).mp
  rwa [e]

omit [Fintype I] in
theorem three (xn : x ≠ 0) (yn : y ≠ 0) (out : y ∉ Submodule.span K {x})
    (fu : f ⬝ᵥ u = 1) (gu : g ⬝ᵥ u = 0) (gv : g ⬝ᵥ v = 1) (fv : f ⬝ᵥ v = 0)
    (fw : f ⬝ᵥ w = 0) (gw : g ⬝ᵥ w = 0)
    (left : tensor f x ∈ W) (right : tensor g y ∈ W)
    (extra : ∃ z : Y, z ≠ 0 ∧ tensor (f+g) z ∈ W)
    (small : finrank K W ≤ 4) :
    finrank K (W.map (LinearMap.applyₗ w)) ≤ 1 := by
  let a := tensor f x
  let b := tensor g y
  obtain ⟨z,zn,add⟩ := extra
  let c := tensor (f+g) z
  have au : a u = x := by change (f ⬝ᵥ u) • x = x;rw [fu,one_smul]
  have av : a v = 0 := by change (f ⬝ᵥ v) • x = 0;rw [fv,zero_smul]
  have bu : b u = 0 := by change (g ⬝ᵥ u) • y = 0;rw [gu,zero_smul]
  have bv : b v = y := by change (g ⬝ᵥ v) • y = y;rw [gv,one_smul]
  have cu : c u = z := by change ((f+g) ⬝ᵥ u) • z = z;rw [add_dotProduct,fu,gu,add_zero,one_smul]
  have cv : c v = z := by change ((f+g) ⬝ᵥ v) • z = z;rw [add_dotProduct,fv,gv,zero_add,one_smul]
  have an : a ≠ 0 := fun e => xn (au.symm.trans (DFunLike.congr_fun e u))
  have bn : b ∉ Submodule.span K {a} := by
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    exact yn (by rw [← bv,← hr,LinearMap.smul_apply,av,smul_zero])
  let D := Submodule.span K {a} ⊔ Submodule.span K {b}
  have cn : c ∉ D := by
    intro h
    obtain ⟨_,ha,_,hb,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [← e,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      au,bu,smul_zero,add_zero] at cu
    rw [← e,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      av,bv,smul_zero,zero_add] at cv
    exact out (lines zn (Submodule.mem_span_singleton.mpr ⟨r,cu⟩) (Submodule.mem_span_singleton.mpr ⟨t,cv⟩))
  let P := D ⊔ Submodule.span K {c}
  let Q := (LinearMap.applyₗ w : (V K →ₗ[K] Y) →ₗ[K] Y)
  have le : P ≤ W ⊓ Q.ker := by
    refine sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨left,?_⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨right,?_⟩))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨add,?_⟩)
    · change (f ⬝ᵥ w) • x = 0;rw [fw,zero_smul]
    · change (g ⬝ᵥ w) • y = 0;rw [gw,zero_smul]
    change ((f+g) ⬝ᵥ w) • z = 0
    rw [add_dotProduct,fw,gw,add_zero,zero_smul]
  have cap := Submodule.finrank_mono le
  unfold P at cap
  rw [Submodule.finrank_sup_span_singleton cn,show finrank K D = _ + 1 from
    Submodule.finrank_sup_span_singleton bn,finrank_span_singleton an] at cap
  have d := count_kernel Q W
  change finrank K (W.map Q) ≤ 1
  omega

end

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.three

/-! Simultaneously choose three centers whose common orthogonal
row is live, with all pairwise sums still in the chart locus. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


omit [Fintype I] in
theorem translated (op : OpenLine K S) (hf : f ∈ S) :
    OpenLine K {x | f+x ∈ S} ∧ (Set.Nonempty {x | f+x ∈ S}) := by
  refine ⟨?_,0,by simpa using hf⟩
  intro x hx y
  change {t : K | f+(x+t • y) ∉ S}.Finite
  simp only [← add_assoc]
  exact op (f+x) hx y

omit [Fintype I] in
theorem sep (H : Submodule K (V K)) (out : f ∉ H) :
    ∃ u : V K, f ⬝ᵥ u = 1 ∧ ∀ x ∈ H, x ⬝ᵥ u = 0 := by
  obtain ⟨v,hv,z⟩ := separate_row _ _ out
  refine ⟨(f ⬝ᵥ v)⁻¹ • v,by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hv],?_⟩
  intro x hx
  rw [dotProduct_smul,z x hx,smul_zero]

omit [Fintype I] in
theorem exchange {P : Submodule K (V K)} (out : f ∉ P)
    (away : g ∉ P ⊔ Submodule.span K {f}) : f ∉ P ⊔ Submodule.span K {g} := by
  intro h
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have nz : c ≠ 0 := by
    intro cn
    rw [cn,zero_smul,add_zero] at e
    exact out (e ▸ hx)
  apply away
  apply (Submodule.smul_mem_iff _ nz).mp
  rw [eq_sub_of_add_eq' e]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    (Submodule.mem_sup_left hx)

theorem choose_next [Infinite K] (op : OpenLine K S) (ne : S.Nonempty)
    (P : Submodule K (V K)) (small : finrank K P ≤ 2)
    (clean : ∀ i, pts a η i ∉ P) {U T : Submodule K (V K)} (uo : U ≠ ⊤) (to' : T ≠ ⊤) :
    ∃ v ∈ S, v ∉ U ∧ v ∉ T ∧ v ∉ P ∧ ∀ i, pts a η i ∉ P ⊔ Submodule.span K {v} := by
  let W : Option (Option (Option I)) → Submodule K (V K)
    | none => U
    | some none => T
    | some (some none) => P
    | some (some (some i)) => P ⊔ Submodule.span K {pts a η i}
  have no (i) : W i ≠ ⊤ := by
    rcases i with _|⟨_|⟨_|i⟩⟩
    · exact uo
    · exact to'
    · intro top
      change P = ⊤ at top
      rw [top,finrank_top,show finrank K (V K) = 4 by simp [V]] at small
      contradiction
    intro top
    have d := Submodule.finrank_sup_span_singleton (clean i)
    change P ⊔ Submodule.span K {pts a η i} = ⊤ at top
    rw [top,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
    exact (show ∀ t : ℕ, 4=t+1 → t ≤ 2 → False by omega) _ d small
  obtain ⟨v,hv,out⟩ := op.avoid ne W no
  exact ⟨v,hv,out none,out (some none),out (some (some none)),
    fun i => exchange (clean i) (out (some (some (some i))))⟩

variable {h : V K}

omit [Fintype I] in
theorem dual_points (fn : f ≠ 0) (out : g ∉ Submodule.span K {f})
    (away : h ∉ pairSpace f g) :
    ∃ u v w : V K, f ⬝ᵥ u = 1 ∧ g ⬝ᵥ u = 0 ∧ h ⬝ᵥ u = 0 ∧
      g ⬝ᵥ v = 1 ∧ f ⬝ᵥ v = 0 ∧ h ⬝ᵥ v = 0 ∧
      h ⬝ᵥ w = 1 ∧ f ⬝ᵥ w = 0 ∧ g ⬝ᵥ w = 0 := by
  have first : f ∉ Submodule.span K {g} := by
    intro mem
    have gn : g ≠ 0 := fun z => out (z.symm ▸ Submodule.zero_mem _)
    have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
      (by rw [finrank_span_singleton gn,finrank_span_singleton fn])
    exact out (eq.ge (Submodule.mem_span_singleton_self _))
  obtain ⟨u,fu,gu⟩ := sep _ (exchange first (by rw [sup_comm];exact away))
  obtain ⟨v,gv,fv⟩ := sep _ (exchange out away)
  obtain ⟨w,hw,fw⟩ := sep _ away
  exact ⟨u,v,w,fu,gu _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
    gu _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),gv,
    fv _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
    fv _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),hw,
    fw _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
    fw _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.dual_points

/-! The residual at a moving center cannot carry the same nonzero
value for every center. A simultaneous lift would cost four words. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


abbrev Rest (a : Square K I) (b : V K) := (I → K) ⧸ code a b

def diff (a : Square K I) (η b : V K) :
    (I → K) →ₗ[K] V K →ₗ[K] Rest a b :=
  ((code a b).mkQ.compRight K).comp (((LinearMap.mul K (I → K)).comp (words a η)).flip)

abbrev locus (a : Square K I) (η b : V K) (q : Rest a b) :=
  (diff a η b).range.comap ((tensor (K:=K)).flip q)

theorem proper [Infinite K] (B : Input a η S) (bn : b ≠ 0)
    (q : Rest a b) (qn : q ≠ 0) : locus a η b q ≠ ⊤ := by
  intro top
  let Y := Submodule.span K {q}
  let L := Y.comap (code a b).mkQ
  let M := Rank344.M a η
  have base : code a b ≤ L := by
    intro x hx
    change (code a b).mkQ x ∈ Y
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact Y.zero_mem
  have cap : finrank K L ≤ 5 := by
    have le := Submodule.finrank_mono (show L.map (code a b).mkQ ≤ Y from
      Submodule.map_comap_le _ _)
    rw [show finrank K Y = 1 from finrank_span_singleton qn] at le
    have d := count_kernel (code a b).mkQ L
    rw [Submodule.ker_mkQ,inf_eq_right.mpr base,four _ bn] at d
    omega
  have inj : Function.Injective ((tensor (K:=K)).flip q) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r h
    by_contra rn
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ rn
    have e : (r ⬝ᵥ u) • q = 0 := DFunLike.congr_fun h u
    rw [dotProduct_comm,hu,one_smul] at e
    exact qn e
  have le : ((tensor (K:=K)).flip q).range ≤ (conductor L M).map (diff a η b) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨x,hx⟩ := (show tensor u q ∈ (diff a η b).range from
      top.ge (show u ∈ (⊤ : Submodule K (V K)) from trivial))
    refine ⟨x,mem_conductor.mpr ?_,hx⟩
    rintro _ ⟨C,hC,rfl⟩
    obtain ⟨w,hw⟩ := hyperplaneInput_surjective η B.data.win.prep.hη ⟨C,hC⟩
    rw [← show (hyperplaneInput η w).val = C from congrArg Subtype.val hw]
    change diff a η b x w ∈ Y
    rw [hx]
    exact Submodule.mem_span_singleton.mpr ⟨u ⬝ᵥ w,rfl⟩
  have high := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at high
  exact no_extension B bn base cap high

theorem bound (bn : b ≠ 0) (live : Live a η r) :
    finrank K ((diff a η b).range ⊓ (LinearMap.applyₗ r).ker :
      Submodule K (V K →ₗ[K] Rest a b)) ≤ 4 := by
  let Q := diff a η b
  let D := ((LinearMap.applyₗ r).comp Q).ker
  let T := LinearMap.mulLeft K (words a η r)
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    exact funext fun i => (mul_eq_zero.mp (congrFun hy i)).resolve_left (live i)
  have inc : D.map T ≤ code a b := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
  have le : Q.range ⊓ (LinearMap.applyₗ r).ker ≤ D.map Q := by
    rintro _ ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,h,rfl⟩
  have d := Submodule.finrank_mono inc
  rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq,four _ bn] at d
  exact (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans d)

theorem live_row {h : V K} (fn : f ≠ 0) (out : g ∉ Submodule.span K {f})
    (away : h ∉ pairSpace f g)
    (avoid : ∀ i, pts a η i ∉ pairSpace f g ⊔ Submodule.span K {h}) :
    ∃ r : V K, Live a η r ∧ f ⬝ᵥ r = 0 ∧ g ⬝ᵥ r = 0 ∧ h ⬝ᵥ r = 0 := by
  let M := pairSpace f g ⊔ Submodule.span K {h}
  have d : finrank K M = 3 := by
    unfold M
    rw [Submodule.finrank_sup_span_singleton away,pairSpace,
      Submodule.finrank_sup_span_singleton out,finrank_span_singleton fn]
  have dim := finrank_coordinateOrthogonal M
  rw [d,Fintype.card_fin] at dim
  obtain ⟨r,hr,rn⟩ := (coordinateOrthogonal M).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp ((show 1 ≤ 4-3 by decide).trans_eq dim.symm))
  have eq : M = coordinateHyperplane r := Submodule.eq_of_le_of_finrank_le
    (fun x hx => (dotProduct_comm r x).trans (hr _ hx))
    (by rw [d];exact (Nat.add_right_cancel (hyper_dim r rn) : finrank K (coordinateHyperplane r) = 3).le)
  refine ⟨r,?_,hr _ (Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self _))),hr _ (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self _))),hr _ (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self _))⟩
  intro i z
  rw [words_apply] at z
  exact avoid i (eq.ge z)

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.proper
#print axioms Length39.WideFour.Fixed.bound

/-! A fixed row that occurs on a nonempty open family of charts
already occurs on the full four-dimensional multiplier space. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


section
variable {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {h u v w : V K} {x y z : Y}
omit [Fintype I] in
theorem triangle (W : Submodule K (V K →ₗ[K] Y)) (small : finrank K W ≤ 4)
    (fu : f ⬝ᵥ u = 1) (gu : g ⬝ᵥ u = 0) (hu : h ⬝ᵥ u = 0)
    (gv : g ⬝ᵥ v = 1) (fv : f ⬝ᵥ v = 0) (hv : h ⬝ᵥ v = 0)
    (hw : h ⬝ᵥ w = 1) (fw : f ⬝ᵥ w = 0) (gw : g ⬝ᵥ w = 0)
    (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0)
    (xy : y ∉ Submodule.span K {x}) (xz : z ∉ Submodule.span K {x})
    (yz : z ∉ Submodule.span K {y})
    (xf : tensor f x ∈ W) (yg : tensor g y ∈ W) (zh : tensor h z ∈ W)
    (fg : ∃ t : Y, t ≠ 0 ∧ tensor (f+g) t ∈ W)
    (fh : ∃ t : Y, t ≠ 0 ∧ tensor (f+h) t ∈ W)
    (gh : ∃ t : Y, t ≠ 0 ∧ tensor (g+h) t ∈ W) : False := by
  have wu := three yn zn yz gv hv hw gw gu hu yg zh gh small
  have wv := three xn zn xz fu hu hw fw fv hv xf zh fh small
  obtain ⟨t,tn,tg⟩ := fg
  have xu : x ∈ W.map (LinearMap.applyₗ u) :=
    ⟨_,xf,show (f ⬝ᵥ u) • x = x by rw [fu,one_smul]⟩
  have yv : y ∈ W.map (LinearMap.applyₗ v) :=
    ⟨_,yg,show (g ⬝ᵥ v) • y = y by rw [gv,one_smul]⟩
  have up := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr xu)
    (wu.trans_eq (finrank_span_singleton xn).symm)
  have vp := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr yv)
    (wv.trans_eq (finrank_span_singleton yn).symm)
  apply xy
  refine lines tn (up.ge ⟨_,tg,?_⟩) (vp.ge ⟨_,tg,?_⟩)
  · change ((f+g) ⬝ᵥ u) • t = t;rw [add_dotProduct,fu,gu,add_zero,one_smul]
  change ((f+g) ⬝ᵥ v) • t = t;rw [add_dotProduct,fv,gv,zero_add,one_smul]
end

theorem motion [Infinite K] (B : Input a η S) (bn : b ≠ 0)
    (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty)
    (have_word : ∀ f ∈ T, ∃ q : Rest a b, q ≠ 0 ∧ tensor f q ∈ (diff a η b).range) : False := by
  let Q := diff a η b
  obtain ⟨U,ou,nu,pair⟩ := pair_open B.data.win.prep
  obtain ⟨f,hf,uf⟩ := meet_open _ _ op ou ne nu
  obtain ⟨x,xn,xf⟩ := have_word f hf
  have fn : f ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [B.data.size];decide)
    exact fun e => pair _ uf i i (e.symm ▸ Submodule.zero_mem _)
  have clean (i : I) : pts a η i ∉ Submodule.span K {f} := by
    intro h
    have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      (by rw [finrank_span_singleton fn,finrank_span_singleton (pts_nonzero B.data.win.prep i)])
    exact pair _ uf i i (Submodule.mem_sup_left (eq.ge (Submodule.mem_span_singleton_self _)))
  obtain ⟨of',nf⟩ := translated op hf
  have ox := proper B bn x xn
  have opf := op.inter of'
  have nef := meet_open _ _ op of' ne nf
  obtain ⟨g,⟨hg,fg⟩,gx,_,out,avoid⟩ := choose_next opf nef (Submodule.span K {f})
    (by rw [finrank_span_singleton fn];decide) clean ox ox
  obtain ⟨y,yn,yg⟩ := have_word g hg
  obtain ⟨og,ng⟩ := translated op hg
  have oy := proper B bn y yn
  obtain ⟨h,⟨⟨hh,fh⟩,gh⟩,hx,hy,away,good⟩ := choose_next (opf.inter og)
    (meet_open _ _ opf og nef ng) (pairSpace f g)
    (by rw [pairSpace,Submodule.finrank_sup_span_singleton out,finrank_span_singleton fn]) avoid ox oy
  obtain ⟨z,zn,zh⟩ := have_word h hh
  have diff' (p q : Rest a b) (qn : q ≠ 0) (l : V K) (no : l ∉ locus a η b p)
      (t : tensor l q ∈ Q.range) : q ∉ Submodule.span K {p} := by
    intro inc
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp inc
    have cn : c ≠ 0 := fun e => qn (by rw [e,zero_smul])
    apply no
    change tensor l p ∈ Q.range
    rw [map_smul] at t
    exact (Submodule.smul_mem_iff _ cn).mp t
  obtain ⟨r,live,fr,gr,hr⟩ := live_row fn out away good
  obtain ⟨u,v,w,fu,gu,hu,gv,fv,hv,hw,fw,gw⟩ := dual_points fn out away
  let W := Q.range ⊓ (LinearMap.applyₗ r).ker
  have mem (l) (lr : l ⬝ᵥ r = 0) (t : Rest a b) (ht : tensor l t ∈ Q.range) : tensor l t ∈ W :=
    ⟨ht,show (l ⬝ᵥ r) • t = 0 by rw [lr,zero_smul]⟩
  have more (l) (hl : l ∈ T) (lr : l ⬝ᵥ r = 0) : ∃ q : Rest a b, q ≠ 0 ∧ tensor l q ∈ W := by
    obtain ⟨q,qn,t⟩ := have_word _ hl
    exact ⟨q,qn,mem _ lr _ t⟩
  exact triangle W (bound bn live) fu gu hu gv fv hv hw fw gw xn yn zn
    (diff' _ _ yn _ gx yg) (diff' _ _ zn _ hx zh) (diff' _ _ zn _ hy zh)
    (mem _ fr _ xf) (mem _ gr _ yg) (mem _ hr _ zh)
    (more _ fg (by rw [add_dotProduct,fr,gr,add_zero]))
    (more _ fh (by rw [add_dotProduct,fr,hr,add_zero]))
    (more _ gh (by rw [add_dotProduct,gr,hr,add_zero]))

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.motion

/-! A nonzero full word into a row line must generate at least
three physical column directions on its support. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


structure Entire (a : Square K I) (η : V K) (S : Set (V K)) (b : V K) where
  box : Input a η S
  bn : b ≠ 0
  y : I → K
  yn : y ≠ 0
  T : End K (V K)
  law : ∀ u, words a η u * y = test a b (T u)

theorem create (B : Input a η S) (bn : b ≠ 0) (y : I → K) (yn : y ≠ 0)
    (zero : diff a η b y = 0) : Nonempty (Entire a η S b) := by
  let U := test a b
  let P := (LinearMap.mulRight K y).comp (words a η)
  refine ⟨B,bn,y,yn,U.leftInverse.comp P,?_⟩
  intro u
  have h : P u ∈ U.range := (Submodule.Quotient.mk_eq_zero (code a b)).mp
    (DFunLike.congr_fun zero u)
  obtain ⟨v,hv⟩ := h
  change P u = U (U.leftInverse (P u))
  rw [← hv,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (test_inj _ bn))]

namespace Entire
variable (A : Entire a η S b)

abbrev supp := {i | A.y i ≠ 0}

theorem active (p : V K) (hp : p ∈ A.T.range) :
    vecMulVec p b ∈ a.toCoefficients.supportedTests A.supp := by
  obtain ⟨u,rfl⟩ := hp
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  change test a b (A.T u) i = 0
  rw [← A.law,Pi.mul_apply,show A.y i = 0 from by_contra hi,mul_zero]

theorem core : A.T.range ≤ groupCore a A.supp := by
  intro p hp
  exact simple_in_core _ _ _ _ A.bn ((Coefficients.mem_supportedTests _ _ _).mp (A.active _ hp))

theorem equals : A.T.range = evaluated a η A.supp := by
  have sub : A.T.ker ≤ coordinateOrthogonal (evaluated a η A.supp) := by
    intro u hu
    have le : evaluated a η A.supp ≤ coordinateHyperplane u := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      have eq := A.law u
      rw [LinearMap.mem_ker.mp hu,map_zero] at eq
      change u ⬝ᵥ pts a η i = 0
      rw [← words_apply]
      exact (mul_eq_zero.mp (congrFun eq i)).resolve_right hi
    exact fun x hx => (dotProduct_comm x u).trans (show u ⬝ᵥ x = 0 from le hx)
  apply Submodule.eq_of_le_of_finrank_le (A.core.trans (core_le _ _ A.box.data.win.prep.hη _))
  have h := Submodule.finrank_mono sub
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at h
  have d := A.T.finrank_range_add_finrank_ker
  have hi := (evaluated a η A.supp).finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at d hi
  exact (show ∀ j k l : ℕ, k ≤ 4-l → j+k=4 → l ≤ 4 → l ≤ j by omega) _ _ _ h d hi

theorem points (i : I) (hi : i ∈ A.supp) : pts a η i ∈ A.T.range :=
  A.equals.ge (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem big [Infinite K] : 3 ≤ finrank K A.T.range := by
  by_contra! low
  have cap := Four.supported_one A.box.rect A.box.data.win.prep.hn A.box.data.size A.box.data.max
    (G:=A.supp) (by rw [← A.equals];exact Nat.le_of_lt_succ low)
  let D : V K →ₗ[K] M4 K := (vecMulVecBilin K K).flip b
  have inj : Function.Injective D := (injective_iff_map_eq_zero _).mpr
    (fun p h => ((outerProduct_eq_zero_iff p b).mp h).resolve_right A.bn)
  have inc : A.T.range.map D ≤ a.toCoefficients.supportedTests A.supp := by
    rintro _ ⟨p,hp,rfl⟩
    exact A.active p hp
  have tiny := (Submodule.finrank_mono inc).trans cap
  rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq] at tiny
  obtain ⟨u,one⟩ := unit_row A.box.data.win.prep
  have hit : A.y = test a b (A.T u) := by rw [← A.law,one,one_mul]
  have nz : A.T u ≠ 0 := fun h => A.yn (hit.trans (by rw [h,map_zero]))
  have need := simple_six A.box.data A.box.rect nz A.bn
    ((Coefficients.mem_supportedTests _ _ _).mp (A.active _ ⟨u,rfl⟩))
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite A.supp)).mp (by omega)
  have point := pts_nonzero A.box.data.win.prep i
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (A.points i hi))
    (tiny.trans_eq (finrank_span_singleton point).symm)
  have count : A.supp.ncard ≤ 3 := by
    apply Four.small_class A.box.rect A.box.data i hi
    intro j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (A.points j hj))
    have l : u ⬝ᵥ pts a η j = 1 := by rw [← words_apply,one];rfl
    rw [← hc,dotProduct_smul,← words_apply,one] at l
    have cn : c = 1 := by simpa using l
    intro v
    rw [words_apply,words_apply,← hc,cn,one_smul]
  omega

end Entire

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.Entire.big

/-! A full fixed-row family consumes twelve extra independent
words. The product killing the row already consumes twelve. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


theorem balance (a : Square K I) (A B C : M4 K) :
    a.toCoefficients.beta B ⬝ᵥ (a.toCoefficients.alpha A * a.toCoefficients.gamma C) =
      trace ((C*B)*A) := by
  rw [a.rotate.exact_formula B C,Coefficients.evaluate,Matrix.sum_mul,trace_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply,Matrix.smul_mul,trace_smul,smul_eq_mul]
  change a.toCoefficients.beta B i * (a.toCoefficients.alpha A i * a.toCoefficients.gamma C i) =
    a.toCoefficients.beta B i * a.toCoefficients.gamma C i * a.toCoefficients.alpha A i
  ring

namespace Entire
variable (A : Entire a η S b)
abbrev extra := (LinearMap.mulRight K A.y).comp a.toCoefficients.alpha

theorem extra_eq (u : V K) (X : M4 K) :
    Second.betaOut a (words a η u * A.extra X) = vecMulVec (X *ᵥ A.T u) b := by
  change Second.betaOut a (words a η u * (a.toCoefficients.alpha X * A.y)) = _
  rw [mul_left_comm,A.law]
  change Second.betaOut a (a.toCoefficients.alpha X * a.toCoefficients.gamma (vecMulVec _ _)) = _
  rw [Second.beta_gamma,mul_vecMulVec]

theorem inj (sur : Function.Surjective A.T) : Function.Injective A.extra := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  apply Matrix.mulVec_injective
  funext y
  obtain ⟨u,rfl⟩ := sur y
  have h := A.extra_eq u X
  rw [hx,mul_zero,map_zero] at h
  rw [zero_mulVec]
  exact ((outerProduct_eq_zero_iff _ _).mp h.symm).resolve_right A.bn

theorem overlap (sur : Function.Surjective A.T) :
    A.extra.range ⊓ a.toCoefficients.gamma.range ≤ A.extra.range ⊓
      (matricesInto (S:=Fin 4) (Submodule.span K {η})).map
        (A.extra.comp (transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap) := by
  rintro _ ⟨⟨X,rfl⟩,⟨C,hC⟩⟩
  refine ⟨⟨_,rfl⟩,X.transpose,?_,?_⟩
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := sur z
    rw [vecMulLinear_apply,vecMul_transpose]
    have e := A.extra_eq u X
    rw [← hC] at e
    change Second.betaOut a (a.toCoefficients.alpha (vecMulVec η u) * a.toCoefficients.gamma C) = _ at e
    rw [Second.beta_gamma,vecMulVec_mul] at e
    obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ A.bn
    have h := congrArg (fun Z : M4 K => Z *ᵥ w) e
    simp only [vecMulVec_mulVec,op_smul_eq_smul,(dotProduct_comm b w).trans hw,one_smul] at h
    exact Submodule.mem_span_singleton.mpr ⟨_,h⟩
  change A.extra X.transpose.transpose = A.extra X
  rw [transpose_transpose]

theorem orth :
    Rank344.M a η * Small.fixedCode a η (Submodule.span K {b}) ≤
      coordinateOrthogonal (A.extra.range ⊔ a.toCoefficients.gamma.range) := by
  apply Submodule.mul_le.mpr
  intro m hm y hy _ hx
  obtain ⟨_,⟨X,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have second : z ⬝ᵥ (m*y) = 0 := by
    have h := Small.full_orth a η (Submodule.mul_mem_mul hm hz) _ (Small.code_sub _ _ _ hy)
    change y ⬝ᵥ (m*z) = 0 at h
    unfold dotProduct at h ⊢
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp only [Pi.mul_apply]
    ring
  change (A.extra X + z) ⬝ᵥ (m*y) = 0
  rw [add_dotProduct,second,add_zero]
  obtain ⟨C,hC,rfl⟩ := hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η A.box.data.win.prep.hη ⟨C,hC⟩
  rw [← show (hyperplaneInput η u).val = C from congrArg Subtype.val hu]
  obtain ⟨B,hB,rfl⟩ := hy
  have e : b ᵥ* B = 0 := (Submodule.mem_iInf _).mp hB.2
    (⟨b,Submodule.mem_span_singleton_self _⟩ : Submodule.span K {b})
  have move : (a.toCoefficients.alpha X * A.y) ⬝ᵥ (words a η u * a.toCoefficients.beta B) =
      a.toCoefficients.beta B ⬝ᵥ (a.toCoefficients.alpha X * (words a η u * A.y)) := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ring
  refine move.trans ?_
  rw [A.law]
  change a.toCoefficients.beta B ⬝ᵥ (a.toCoefficients.alpha X *
    a.toCoefficients.gamma (vecMulVec (A.T u) b)) = 0
  rw [balance,vecMulVec_mul,e,vecMulVec_zero,Matrix.zero_mul,trace_zero]

theorem no_four (sur : Function.Surjective A.T) : False := by
  have hy := A.box.data.win.prep.hη
  let M := Rank344.M a η
  let L := Submodule.span K {b}
  let Y := Small.fixedCode a η L
  have dy : finrank K Y = 9 := by
    rw [show finrank K Y = _ from Small.code_dim a η L hy,show finrank K L = 1 from
      finrank_span_singleton A.bn]
  have dm : 4 ≤ finrank K M := by
    have l := Submodule.finrank_mono
      (show (words a η).range ≤ M from by rintro _ ⟨x,rfl⟩;exact words_mem _ _ _)
    rw [LinearMap.finrank_range_of_inj (words_injective _ _ hy),show finrank K (V K) = 4 by simp [V]] at l
    exact l
  have growth := coordinate_product_growth_of_noZeroDivisors M Y
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 4).trans dm))
    (Submodule.one_le_finrank_iff.mp ((by decide : 1 ≤ 9).trans_eq dy.symm))
    (fun m hm y hy => A.box.data.win.prep.hnz _ hm _ (Small.code_sub _ _ _ hy))
  have cost := Submodule.finrank_sup_add_finrank_inf_eq A.extra.range a.toCoefficients.gamma.range
  rw [LinearMap.finrank_range_of_inj (A.inj sur),a.finrank_range_gamma,Fintype.card_fin,
    show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at cost
  have tiny : finrank K (A.extra.range ⊓ a.toCoefficients.gamma.range : Submodule K (I → K)) ≤ 4 := by
    have p := (Submodule.finrank_mono ((A.overlap sur).trans inf_le_right)).trans
      (Submodule.finrank_map_le _ _)
    rw [finrank_matricesInto,finrank_span_singleton hy,Fintype.card_fin] at p
    exact p
  have high := Submodule.finrank_mono A.orth
  rw [finrank_coordinateOrthogonal,A.box.data.size] at high
  change finrank K (M*Y) ≤ _ at high
  omega
end Entire

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.Entire.no_four

/-! Restrict the second labels to the support of a full first word.
Their products on the kernel of the fixed row vanish under synthesis. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


namespace Entire
variable (A : Entire a η S b)

abbrev read := (LinearMap.mulRight K A.y).comp a.toCoefficients.beta
abbrev narrow := (vecMulBilin K K b).ker.map A.read
abbrev width := a.toCoefficients.supportedTestImage A.supp
abbrev tests := a.toCoefficients.supportedTests A.supp
abbrev restricted := Submodule.span K (a.V '' A.supp)
abbrev mult := Rank344.M a η * A.narrow

theorem read_value (B : M4 K) : A.read B = a.toCoefficients.beta B * A.y := rfl

theorem read_lower : finrank K A.restricted ≤ finrank K A.read.range := by
  let T := A.read.rangeRestrict.dualMap
  have sub : A.restricted.map matrixTracePairing ≤ T.range := by
    rw [restricted,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    let p := (LinearMap.proj i : (I → K) →ₗ[K] K).domRestrict A.read.range
    refine ⟨(A.y i)⁻¹ • p,?_⟩
    apply LinearMap.ext
    intro B
    rw [matrixTracePairing_apply,trace_mul_comm]
    change (A.y i)⁻¹ * (a.toCoefficients.beta B i * A.y i) = a.toCoefficients.beta B i
    rw [mul_comm _ (A.y i),inv_mul_cancel_left₀ (show A.y i ≠ 0 from hi)]
  have le := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le _)
  rw [← (Submodule.equivMapOfInjective _ matrixTracePairing_injective _).finrank_eq,
    Subspace.dual_finrank_eq] at le
  exact le

theorem narrow_lower : finrank K A.restricted ≤ finrank K A.narrow + 4 := by
  let P : M4 K →ₗ[K] V K := vecMulBilin K K b
  have le := Submodule.finrank_mono (show P.ker ⊓ A.read.ker ≤ A.read.ker from inf_le_right)
  have eq := count_kernel A.read P.ker
  have d := A.read.finrank_range_add_finrank_ker
  have e := P.finrank_range_add_finrank_ker
  have up := P.range.finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at up
  change finrank K A.narrow + _ = _ at eq
  exact A.read_lower.trans ((show ∀ u v p q m n t : ℕ, q ≤ v → t+q=n → u+v=m → p+n=m → p ≤ 4 →
    u ≤ t+4 by omega) _ _ _ _ _ _ _ le eq d e up)

abbrev synth (a : Square K I) := Fintype.linearCombination K a.U

theorem synth_eval (a : Square K I) (B C : M4 K) :
    synth a (a.toCoefficients.beta B * a.toCoefficients.gamma C) = C * B :=
  (Fintype.linearCombination_apply K a.U _).trans (a.rotate.exact_formula B C).symm

theorem mult_sub : A.mult ≤ (coordinateProjection K A.supp).range ⊓ (synth a).ker := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨X,hX,rfl⟩ _ ⟨B,hB,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η A.box.data.win.prep.hη ⟨X,hX⟩
  rw [← show (hyperplaneInput η u).val = X from congrArg Subtype.val hu]
  change words a η u * (a.toCoefficients.beta B * A.y) ∈ _
  constructor
  · refine ⟨words a η u * (a.toCoefficients.beta B * A.y),?_⟩
    funext i
    rw [coordinateProjection_apply]
    by_cases hit : i ∈ A.supp
    · rw [Set.indicator_of_mem hit]
    rw [Set.indicator_of_notMem hit,Pi.mul_apply,Pi.mul_apply,
      show A.y i = 0 from by_contra hit,mul_zero,mul_zero]
  apply LinearMap.mem_ker.mpr
  rw [mul_left_comm,A.law]
  change synth a (a.toCoefficients.beta B * a.toCoefficients.gamma (vecMulVec (A.T u) b)) = 0
  rw [synth_eval,vecMulVec_mul,show b ᵥ* B = 0 from hB,vecMulVec_zero]

theorem mult_upper (three : finrank K A.T.range = 3) :
    12 + finrank K A.mult ≤ A.supp.ncard := by
  let P := (coordinateProjection K A.supp).range
  have le : labelsGroup a A.supp ≤ P.map (synth a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨Pi.single i 1,⟨Pi.single i 1,?_⟩,?_⟩
    · funext j
      rw [coordinateProjection_apply]
      by_cases hj : j ∈ A.supp
      · rw [Set.indicator_of_mem hj]
      rw [Set.indicator_of_notMem hj,Pi.single_eq_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi))]
    simp [synth,Fintype.linearCombination_apply,Pi.single_apply]
  have h := (Submodule.finrank_mono (matricesColumns_le_of_le_core
    (labelsGroup a A.supp) _ A.core)).trans (Submodule.finrank_mono le)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin,three] at h
  exact (Nat.add_le_add h (Submodule.finrank_mono A.mult_sub)).trans
    ((count_kernel (synth a) P).le.trans (projection_size _))
end Entire

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.Entire.mult_upper

/-! In the three-column case the second product occupies at least
three dimensions. The support budgets force an invariant product
and all tests on the corresponding row and column spaces. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


namespace Entire
variable (A : Entire a η S b)

theorem mult_big [Infinite K] (three : finrank K A.T.range = 3) :
    3 ≤ finrank K A.mult := by
  by_contra! tiny
  let J := {i | Projection44.active A.narrow i}
  let F (i : J) := ((LinearMap.proj i.val : (I → K) →ₗ[K] K).domRestrict A.narrow).ker
  have proper (i : J) : F i ≠ ⊤ := by
    intro h
    obtain ⟨x,hx,xn⟩ := i.property
    exact xn (LinearMap.mem_ker.mp (h.ge (show (⟨x,hx⟩ : A.narrow) ∈ ⊤ from trivial)))
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F proper
  let D := (LinearMap.mulRight K z.val).comp (words a η)
  have le : D.range ≤ A.mult := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mul_mem_mul (words_mem _ _ _) z.property
  have out : ¬D.ker ≤ A.T.ker := by
    intro sub
    have low := Submodule.finrank_mono sub
    have cap := (Submodule.finrank_mono le).trans_lt tiny
    have d := D.finrank_range_add_finrank_ker
    have t := A.T.finrank_range_add_finrank_ker
    exact (show ∀ p q r s m : ℕ, q ≤ s → p < 3 → p+q=m → r+s=m → r=3 → False by omega)
      _ _ _ _ _ low cap d t three
  obtain ⟨u,hu,un⟩ := Set.not_subset.mp out
  let G := {i | test a b (A.T u) i ≠ 0}
  have need : 6 ≤ G.ncard := simple_six A.box.data A.box.rect
    (show A.T u ≠ 0 from un) A.bn (fun i hi => by_contra hi)
  have small : G.ncard ≤ 2 := by
    apply row_cap A.box.data A.box.rect A.bn
    intro B hB
    apply LinearMap.mem_ker.mpr
    funext i
    have live : words a η u i.val * A.y i.val ≠ 0 :=
      fun e => i.property ((congrFun (A.law u).symm i.val).trans e)
    have n := mul_ne_zero_iff.mp live
    have dead := (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hu) i.val)).resolve_left n.1
    have off : i.val ∉ J := fun hi => hz ⟨i.val,hi⟩ (LinearMap.mem_ker.mpr dead)
    have k : a.toCoefficients.beta B i.val * A.y i.val = 0 :=
      by_contra (fun e => off ⟨A.read B,⟨B,hB,rfl⟩,e⟩)
    exact (mul_eq_zero.mp k).resolve_right n.2
  omega

theorem columns (_three : finrank K A.T.range = 3) :
    ∀ i ∈ A.supp, (a.U i).transpose ∈ matricesInto (S:=Fin 4) A.T.range := by
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  rw [vecMulLinear_apply,vecMul_transpose]
  by_cases xn : x = 0
  · rw [xn,mulVec_zero];exact Submodule.zero_mem _
  have le := A.core.trans (core_le a _ xn _)
  have eq := Submodule.eq_of_le_of_finrank_le le (by
    have d := A.box.data.max A.supp x
    rw [group_range,group_range,← A.equals] at d
    exact d)
  exact eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem restricted_big [Infinite K] (two : finrank K A.width = 2) :
    9 ≤ finrank K A.restricted := by
  by_contra! bad
  have le : matricesInto (S:=Fin 4) A.width ≤ A.restricted :=
    a.matricesInto_supportedTestImage_le_span A.supp
  have eq := Submodule.eq_of_le_of_finrank_le le
    (by rw [finrank_matricesInto,Fintype.card_fin,two];exact Nat.le_of_lt_succ bad)
  have small := Length39.row_plane a A.box.data.win.prep.hn A.box.data.size.le A.supp _ two
    (fun i hi => eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩))
  have low := a.supportedTestImage_mass A.supp
  change Fintype.card (Fin 4) * finrank K A.width ≤ finrank K A.restricted at low
  rw [Fintype.card_fin,two] at low
  have hi : finrank K A.restricted ≤ A.supp.ncard := a.rotate.finrank_span_coefficients_le_ncard _
  omega

theorem profile [Infinite K] (three : finrank K A.T.range = 3) :
    A.mult = A.narrow ∧ finrank K A.tests = 3 * finrank K A.width ∧
      2 ≤ finrank K A.width := by
  have rect : RectBound K 1 16 := by
    intro n q
    have d := q.toCoefficients.gamma.range.finrank_le
    rw [q.finrank_range_gamma,Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at d
    exact d
  have hr := A.box.data.size
  have p := A.box.data.win.prep
  have left := external a A.T.range A.supp (A.columns three) three (r:=16) rect
  rw [hr] at left
  have right := a.supportedTests_internal_budget_of_hyperplane A.supp η p.hη p.h1
  have top := a.supportedTests_capacity _ A.supp (A.columns three)
  have mass := a.supportedTestImage_mass A.supp
  rw [Fintype.card_fin] at right mass
  rw [three] at top
  change A.supp.ncard + 4*3 + 16 ≤ 39 + finrank K A.tests at left
  change finrank K A.tests + 4 * finrank K A.width ≤ A.supp.ncard + finrank K A.width at right
  change finrank K A.tests ≤ 3 * finrank K A.width at top
  change 4 * finrank K A.width ≤ finrank K A.restricted at mass
  have le : A.narrow ≤ A.mult := le_mul_of_one_mem _ _ p.h1
  have lower := Submodule.finrank_mono le
  have hi := A.mult_upper three
  have need := A.mult_big three
  have floor := A.narrow_lower
  have tw := A.restricted_big
  have d : 2 ≤ finrank K A.width := by omega
  have low : 3 * finrank K A.width ≤ finrank K A.narrow + 1 := by
    by_cases e : finrank K A.width = 2
    · have := tw e
      omega
    omega
  refine ⟨(Submodule.eq_of_le_of_finrank_le le (by omega)).symm,by omega,d⟩

end Entire

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.Entire.profile

/-! The invariant restricted product breaks into classes.
On each class the first labels span at most two dimensions, too
few for any nonzero action of a saturated test space. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


namespace Entire
variable (A : Entire a η S b)

theorem all_cols (C : M4 K) (hc : C ∈ A.tests) (y : V K) : C *ᵥ y ∈ A.T.range := by
  have h : C *ᵥ y ∈ groupCore a A.supp := by
    intro x
    rw [← Matrix.mul_vecMulVec]
    exact a.mul_mem_span_of_gamma_supported A.supp _ ((Coefficients.mem_supportedTests _ _ _).mp hc) _
  rw [A.equals]
  exact core_le _ _ A.box.data.win.prep.hη _ h

theorem all_rows (C : M4 K) (hc : C ∈ A.tests) (y : V K) : y ᵥ* C ∈ A.width :=
  (le_iSup (fun D : A.tests => D.val.vecMulLinear.range) ⟨C,hc⟩) ⟨y,rfl⟩

theorem enough (three : finrank K A.T.range = 3)
    (exact' : finrank K A.tests = 3 * finrank K A.width)
    (B : M4 K) (low : finrank K (A.tests.map (LinearMap.mulRight K B)) ≤ 2) :
    ∀ r ∈ A.width, r ᵥ* B = 0 := by
  intro r hr
  by_contra nz
  let F := A.width ⊓ B.vecMulLinear.ker
  let X := A.tests ⊓ (LinearMap.mulRight K B).ker
  let L := coordinateOrthogonal A.T.range
  let T := rowLinearEquiv.toLinearMap.comp X.subtype
  have tiny := Submodule.finrank_lt_finrank_of_lt
    (show F < A.width from lt_of_le_not_ge inf_le_left (fun h => nz (h hr).2))
  have into (C : X) : (T C).range ≤ F := by
    rintro _ ⟨y,rfl⟩
    change (rowLinearEquiv C.val) y ∈ F
    rw [rowLinearEquiv_apply,vecMulLinear_apply]
    refine ⟨A.all_rows _ C.property.1 y,LinearMap.mem_ker.mpr ?_⟩
    rw [vecMulLinear_apply,vecMul_vecMul,show C.val * B = 0 from C.property.2,vecMul_zero]
  have ker (C : X) : L ≤ (T C).ker := by
    intro x hx
    change (rowLinearEquiv C.val) x = 0
    rw [rowLinearEquiv_apply,vecMulLinear_apply]
    funext j
    have h := hx _ (A.all_cols _ C.property.1 (Pi.single j 1))
    change (C.val *ᵥ Pi.single j 1) ⬝ᵥ x = 0 at h
    rw [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at h
    exact h
  have cap := finrank_le_annihilator_capacity L F T
    (rowLinearEquiv.injective.comp X.injective_subtype) into ker
  have ld : finrank K L = 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,three,Fintype.card_fin]
  rw [ld,show finrank K (V K) = 4 by simp [V]] at cap
  have d := count_kernel (LinearMap.mulRight K B) A.tests
  change _ + finrank K X = _ at d
  exact (show ∀ x y s t n : ℕ, x < y → s ≤ (4-1)*x → t+s=n → n=3*y → t≤2 → False by omega)
    _ _ _ _ _ tiny cap d exact' low

theorem on_support (C : M4 K) (hc : C ∈ A.tests) (B : M4 K)
    (off : ∀ i ∉ G, A.read B i = 0) : C * B ∈ labelsGroup a G := by
  rw [← synth_eval a,synth,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ G
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  rw [Pi.mul_apply]
  by_cases hj : i ∈ A.supp
  · have h : a.toCoefficients.beta B i = 0 :=
      (mul_eq_zero.mp (off i hi)).resolve_right hj
    rw [h,zero_mul,zero_smul]
    exact Submodule.zero_mem _
  rw [(Coefficients.mem_supportedTests _ _ _).mp hc i hj,mul_zero,zero_smul]
  exact Submodule.zero_mem _

theorem zero_at_class [Infinite K] (three : finrank K A.T.range = 3)
    (exact' : finrank K A.tests = 3 * finrank K A.width)
    (B : M4 K) (same : High39.Last.Class a η G)
    (i : I) (hi : i ∈ G) (off : ∀ i ∉ G, A.read B i = 0) : ∀ C ∈ A.tests, C * B = 0 := by
  have sub : A.tests.map (LinearMap.mulRight K B) ≤ labelsGroup a G := by
    rintro _ ⟨C,hc,rfl⟩
    exact A.on_support _ hc _ off
  have small : finrank K (labelsGroup a G) ≤ 2 := by
    rcases Four.split same A.box.rect A.box.data.win.prep A.box.data.size i hi with eq|few
    · have le : labelsGroup a G ≤ Submodule.span K {a.U i} := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        rw [eq _ hj]
        exact Submodule.mem_span_singleton_self _
      have d := Submodule.finrank_mono le
      rw [finrank_span_singleton (A.box.data.win.prep.hn i).1] at d
      exact d.trans (by decide)
    exact (a.finrank_span_coefficients_le_ncard G).trans few
  have kill := A.enough three exact' B ((Submodule.finrank_mono sub).trans small)
  intro C hc
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  apply LinearMap.ext
  intro y
  rw [vecMulLinear_apply,← vecMul_vecMul,LinearMap.zero_apply]
  exact kill _ (A.all_rows _ hc y)

end Entire

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.Entire.zero_at_class

/-! All fixed-row possibilities are excluded, both globally and
over a nonempty open set of hyperplanes. -/
namespace Length39.WideFour.Fixed
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}

variable {G J : Set I} {L E : Submodule K (I → K)}


namespace Entire
variable (A : Entire a η S b)

include A
theorem impossible [Infinite K] : False := by
  have low := A.big
  have cap := A.T.range.finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at cap
  have small : finrank K A.T.range ≠ 4 := fun h => A.no_four (LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (h.trans (by simp [V]))))
  have three : finrank K A.T.range = 3 := by omega
  obtain ⟨stab,exact',large⟩ := A.profile three
  let M := Rank344.M a η
  let L := A.narrow
  have one : (1 : I → K) ∈ M := A.box.data.win.prep.h1
  have fix : conductor L M = L := by
    apply le_antisymm (conductor_le_of_one_mem _ _ one)
    exact fun x hx => mem_conductor.mpr (fun m hm => stab.le (Submodule.mul_mem_mul hm hx))
  have ordinary (i) : High39.Last.Class a η (coordinateComponent L i) := by
    have h := saturated_component_restriction_finrank_le M L one i
    rw [fix,show M * L = L from stab,Nat.sub_self] at h
    exact class_of_rank one h
  let T := Set.range (coordinateComponent L)
  let _ := Fintype.ofFinite T
  have all (B : M4 K) (hb : b ᵥ* B = 0) : ∀ C ∈ A.tests, C * B = 0 := by
    have lift (c : T) : ∃ B' : M4 K, A.read B' = coordinateProjection K c.val (A.read B) ∧
        ∀ C ∈ A.tests, C * B' = 0 := by
      obtain ⟨_,i,rfl⟩ := c
      have h : A.read B ∈ L := ⟨B,hb,rfl⟩
      obtain ⟨B',_,e⟩ := coordinateComponent_stable L i _ h
      refine ⟨B',e,A.zero_at_class three exact' B' (ordinary i) i (mem_coordinateComponent_self L i) ?_⟩
      intro j hj
      change A.read B' = _ at e
      rw [e,coordinateProjection_apply,Set.indicator_of_notMem hj]
    choose X read zero using lift
    have eq : A.read (B - ∑ c, X c) = 0 := by
      rw [map_sub,map_sum]
      simp_rw [read]
      rw [sum_coordinateProjection_eq (fun c : T => c.val) (coordinateBlocks_pairwise_disjoint L)
        (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self L i⟩),sub_self]
    intro C hc
    have z := A.on_support (G:=∅) C hc _ (fun i _ => congrFun eq i)
    rw [labelsGroup,Set.image_empty,Submodule.span_empty,Submodule.mem_bot,Matrix.mul_sub,
      Matrix.mul_sum,Finset.sum_eq_zero (fun c _ => zero c C hc),sub_zero] at z
    exact z
  have sub : A.width ≤ Submodule.span K {b} := by
    apply iSup_le
    intro C
    rintro _ ⟨x,rfl⟩
    by_contra out
    obtain ⟨y,hit,van⟩ := separate_row _ _ out
    obtain ⟨v,vn⟩ := exists_ne (0 : V K)
    have z := all (vecMulVec y v)
      (by rw [vecMul_vecMulVec,van _ (Submodule.mem_span_singleton_self _),zero_smul])
      _ C.property
    rw [mul_vecMulVec] at z
    have kill := ((outerProduct_eq_zero_iff _ _).mp z).resolve_right vn
    apply hit
    rw [vecMulLinear_apply,← dotProduct_mulVec,kill,dotProduct_zero]
  have h := large.trans (Submodule.finrank_mono sub)
  rw [finrank_span_singleton A.bn] at h
  contradiction

end Entire

theorem no_fixed_at [Infinite K] (A : Data a η S 4) (rect : RectBound K 3 33) (bn : b ≠ 0)
    (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty)
    (have_word : ∀ f ∈ T, f ≠ 0 ∧ ∃ y : I → K, y ≠ 0 ∧
      ∀ v : V K, f ⬝ᵥ v = 0 → words a η v * y ∈ code a b) : False := by
  let B : Input a η S := ⟨A,rect⟩
  apply motion B bn T op ne
  intro f hf
  obtain ⟨fn,y,yn,hy⟩ := have_word f hf
  let Q := diff a η b
  have mem : y ∈ fibre Q f := fun v hv => (Submodule.Quotient.mk_eq_zero _).mpr (hy v hv)
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  have fu : f ⬝ᵥ u = 1 := (dotProduct_comm _ _).trans hu
  have eq : Q y = tensor f (Q y u) := by
    apply LinearMap.ext
    intro v
    rw [fibre_value Q _ _ mem u (by rw [fu];exact one_ne_zero),fu,div_one]
    rfl
  refine ⟨Q y u,?_,y,eq⟩
  intro z
  rw [z,map_zero] at eq
  obtain ⟨A⟩ := create B bn y yn eq
  exact A.impossible

theorem no_fixed [Infinite K] (B : Box a η S) (bn : b ≠ 0)
    (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty)
    (have_word : ∀ f ∈ T, f ≠ 0 ∧ ∃ y : I → K, y ≠ 0 ∧
      ∀ v : V K, f ⬝ᵥ v = 0 → words a η v * y ∈ code a b) : False := by
  exact no_fixed_at B.data B.rect bn T op ne have_word

end
end Length39.WideFour.Fixed

#print axioms Length39.WideFour.Fixed.no_fixed_at
#print axioms Length39.WideFour.Fixed.no_fixed
