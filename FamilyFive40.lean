module

public import CtrlFive40
public import FiveBlocked40

@[expose] public section

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth Length39.Projected
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


/-! The projected column dimension is the rank of a map on four
copies of a five-dimensional fiber. Its kernel is itself a fiber. -/

structure Panel (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 5
  rect : RectBound K 3 33
  small : ∀ f ∈ S, finrank K (chartSpan a η f) ≤ 25
  positive : ∀ f ∈ S, ∀ {c : I → Kˣ} {J : Chart K} {R : Test K},
    Ready (a.rescale c) η J R f → 0 < finrank K (D3 (a.rescale c) η J)
  few : finrank K (fullZ a η) < 5

namespace Panel
abbrev Inputs (K I : Type*) := Fin 4 → I → K

def sample (a : Square K I) (η : V K) : Inputs K I →ₗ[K] Maps K :=
  ∑ j : Fin 4, ((High39.Last.columns a η).flip (Pi.single j 1)).comp (LinearMap.proj j)

def augmented (a : Square K I) (η : V K) :
    Inputs K I →ₗ[K] V K →ₗ[K] V K × (Fin 4 → QuotB a η) where
  toFun z := (sample a η z).prod (LinearMap.pi fun j => globalDefect a η (z j))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · exact DFunLike.congr_fun (map_add (sample a η) x y) u
    funext j
    exact DFunLike.congr_fun (map_add (globalDefect a η) (x j) (y j)) u
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · exact DFunLike.congr_fun (map_smul (sample a η) c x) u
    funext j
    exact DFunLike.congr_fun (map_smul (globalDefect a η) c (x j)) u

abbrev four (a : Square K I) (η f : V K) : Submodule K (Inputs K I) :=
  Submodule.pi Set.univ fun _ => atZ a η f

theorem mem_four {x : Inputs K I} :
    x ∈ four a η f ↔ ∀ j, x j ∈ atZ a η f := by
  simp [four,Submodule.mem_pi]

theorem indexed :
    (four a η f).map ((restrict f).comp (sample a η)) = projectedMaps a η f := by
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [LinearMap.comp_apply,sample,LinearMap.sum_apply,map_sum]
    exact Submodule.sum_mem _ fun j _ => projected_in (mem_four.mp hz j) _
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,x,rfl⟩
  let w (i : Fin 4) := x i • z
  refine ⟨w,mem_four.mpr (fun i => Submodule.smul_mem _ _ hz),?_⟩
  have h : sample a η w = High39.Last.columns a η z x := by
    rw [sample,LinearMap.sum_apply]
    have eq : x = ∑ j, x j • Pi.single j 1 := by funext i; simp [Pi.single_apply]
    conv_rhs => rw [eq,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change High39.Last.columns a η (x j • z) (Pi.single j 1) = _
    rw [map_smul,LinearMap.smul_apply,map_smul]
  rw [LinearMap.comp_apply,h]
  rfl

omit [Fintype I] in
theorem restricted_zero (T : Maps K) :
    restrict f T = 0 ↔ ∀ u, f ⬝ᵥ u = 0 → T u = 0 := by
  constructor
  · intro h u hu
    exact DFunLike.congr_fun h (⟨u,hu⟩ : coordinateHyperplane f)
  intro all
  exact LinearMap.ext fun u => all u.val u.property

theorem augmented_ker :
    four a η f ⊓ ((restrict f).comp (sample a η)).ker = fibre (augmented a η) f := by
  ext x
  constructor
  · intro h u hu
    change (sample a η x u, fun j => globalDefect a η (x j) u) = (0,fun _ => 0)
    have e : (restrict f) (sample a η x) = 0 := LinearMap.mem_ker.mp h.2
    have fs : sample a η x u = 0 := (restricted_zero _).mp e u hu
    rw [fs]
    congr 1
    funext j
    have h' := mem_four.mp h.1 j
    rw [← global_fibre] at h'
    exact h' u hu
  intro h
  have eq (u : V K) (hu : f ⬝ᵥ u = 0) : sample a η x u = 0 ∧
      (fun j => globalDefect a η (x j) u) = (fun _ => 0) :=
    Prod.mk.inj (show (sample a η x u, fun j => globalDefect a η (x j) u) = (0,fun _ => 0)
      from h u hu)
  constructor
  · apply mem_four.mpr
    intro j
    rw [← global_fibre]
    exact fun u hu => congrFun (eq u hu).2 j
  apply LinearMap.mem_ker.mpr
  exact (restricted_zero (sample a η x)).mpr fun u hu => (eq u hu).1

variable (A : Panel a η S)
include A

theorem peak (hf : f ∈ S) :
    finrank K (projectedMaps a η f) + finrank K (fibre (augmented a η) f) = 20 := by
  have d := count_kernel ((restrict f).comp (sample a η)) (four a η f)
  rw [indexed,augmented_ker] at d
  let p : (Fin 4 → atZ a η f) →ₗ[K] Inputs K I :=
    LinearMap.pi fun j => (atZ a η f).subtype.comp (LinearMap.proj j)
  have inj : Function.Injective p := fun x y h => funext fun j => Subtype.ext (congrFun h j)
  have ran : p.range = four a η f := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact mem_four.mpr (fun j => (x j).property)
    intro y hy
    exact ⟨fun j => ⟨y j,mem_four.mp hy j⟩,rfl⟩
  rw [d,← ran,LinearMap.finrank_range_of_inj inj]
  simp [Module.finrank_pi_fintype,A.data.win.dim f hf]

theorem high_open {U : Set (V K)} (op : OpenLine K U) (sub : U ⊆ S)
    (hf : f ∈ U) (hi : 4 ≤ finrank K (projectedMaps a η f)) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ U ∧
      ∀ g ∈ T, 4 ≤ finrank K (projectedMaps a η g) := by
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ (A.data.win.center _ (sub hf)).1
  let Q := augmented a η
  let L := {g | g ∉ coordinateHyperplane x}
  let P := {g | finrank K (wedge Q x g).ker ≤ 16}
  have ok : OpenLine K P := kernel_open _ _
  have nz (g) (hg : g ∈ L) : g ⬝ᵥ x ≠ 0 := fun e => hg ((dotProduct_comm _ _).trans e)
  have fl : f ∈ L := fun e => zero_ne_one ((show x ⬝ᵥ f = 0 from e).symm.trans hx)
  have fp : f ∈ P := by
    change finrank K (wedge Q x f).ker ≤ 16
    rw [wedge_ker _ _ _ (nz _ fl)]
    have d := A.peak (sub hf)
    unfold Q
    omega
  refine ⟨U ∩ L ∩ P,(op.inter (outside_open _)).inter ok,⟨f,⟨hf,fl⟩,fp⟩,fun _ h => h.1.1,?_⟩
  rintro g ⟨⟨hg,gl⟩,gp⟩
  have d := A.peak (sub hg)
  change finrank K (wedge Q x g).ker ≤ 16 at gp
  rw [wedge_ker _ _ _ (nz _ gl)] at gp
  unfold Q at gp
  omega
end Panel

end
end Length39.FiveVar
#print axioms Length39.FiveVar.Panel.high_open

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Tests Length39.Projected High39.Planes
variable {w : coordinateHyperplane f} {J : Chart K} {R : Test K} {c : I → Kˣ}
theorem projected_cap [Infinite K] (G : Window a η S 5) (hr : Fintype.card I = 39)
    (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0) :
    finrank K (rowQ a η f w).ker ≤ 2 := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units G hr hf
  have rn : w.val ≠ 0 := fun h => wn (Subtype.ext h)
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have bound := occupied G.prep (atZ a η f) rn live
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ w.property)
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ fp)
    (rowQ a η f w).ker (by
      intro z hz x hx
      apply blocked_matrix
      intro y
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨_,projected_in hz y⟩)
  rw [G.dim _ hf] at bound
  exact (show ∀ k : ℕ, 5 ≤ (4-k)*3 → k ≤ 2 by omega) _ bound



def observe (a : Square K I) (η f : V K) : V K →ₗ[K] V K →ₗ[K] (atZ a η f → V K) where
  toFun u :=
    { toFun b := fun z => b ᵥ* block a η z.val u
      map_add' := by intro b y;funext z;exact add_vecMul _ _ _
      map_smul' := by intro k b;funext z;exact smul_vecMul _ _ _ }
  map_add' := by
    intro u x
    apply LinearMap.ext
    intro b
    funext z
    change b ᵥ* block a η z.val (u+x) = b ᵥ* block a η z.val u + b ᵥ* block a η z.val x
    rw [map_add,vecMul_add]
  map_smul' := by
    intro k u
    apply LinearMap.ext
    intro b
    funext z
    change b ᵥ* block a η z.val (k • u) = k • (b ᵥ* block a η z.val u)
    rw [map_smul,vecMul_smul]

theorem recover_row (w : coordinateHyperplane f) :
    (observe a η f w.val).ker ≤ (rowQ a η f w).ker := by
  intro b hb
  let T : (coordinateHyperplane f →ₗ[K] V K) →ₗ[K] K :=
    (dotProductBilin K K b).comp (LinearMap.applyₗ w)
  have sub : projectedMaps a η f ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,y,rfl⟩
    have e : b ᵥ* block a η z w.val = 0 := congrFun (LinearMap.mem_ker.mp hb) ⟨z,hz⟩
    change b ⬝ᵥ (block a η z w.val *ᵥ y) = 0
    rw [dotProduct_mulVec,e,zero_dotProduct]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro F
  change F.val w ⬝ᵥ b = 0
  rw [dotProduct_comm]
  exact sub F.property

theorem observe_iff (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f)
    (b : V K) (u : P3 K) :
    observe a η f (u ᵥ* J) b = 0 ↔ b ∈ blocked (family (a.rescale c) η J) u := by
  constructor
  · intro eq
    apply mem_blocked.mpr
    intro z
    let w := (coordinateScale c).symm z.val
    have mem : w ∈ atZ a η f := by
      apply (mem_rescaled a η c f w).mp
      rw [atZ_chart _ _ _ fn J R rd.core.hR rd.hf]
      change coordinateScale c ((coordinateScale c).symm z.val) ∈ _
      rw [LinearEquiv.apply_symm_apply]
      exact z.property
    have back : changeWords a η f c J R fn rd ⟨w,mem⟩ = z :=
      Subtype.ext ((coordinateScale c).apply_symm_apply _)
    rw [← back]
    apply Subtype.ext
    change b ᵥ* second (a.rescale c) η J (changeWords _ _ _ _ _ _ _ _ _) u = 0
    rw [block_chart]
    exact congrFun eq ⟨w,mem⟩
  intro hb
  funext z
  have e := congrArg Subtype.val (mem_blocked.mp hb (changeWords a η f c J R fn rd z))
  change b ᵥ* second (a.rescale c) η J (changeWords a η f c J R fn rd z) u = 0 at e
  rw [block_chart] at e
  exact e

structure WideCenter (a : Square K I) (η f : V K) : Prop where
  dim : finrank K (projectedMaps a η f) = 4
  high : ∀ w : coordinateHyperplane f, w ≠ 0 → finrank K (rowQ a η f w).ker ≤ 1

namespace WideCenter
variable (W : WideCenter a η f)
include W

theorem wide : Wide (observe a η f) f := by
  intro x xn fx
  exact (Submodule.finrank_mono (recover_row ⟨x,fx⟩)).trans
    (W.high _ (fun h => xn (congrArg Subtype.val h)))

theorem highRows (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f) : HighRows (a.rescale c) η J := by
  intro u un
  have hu : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  refine (Submodule.finrank_mono (into_row fn rd u hu)).trans (W.high _ ?_)
  exact fun zero => un (rows_inj _ _ rd.core.hR ((congrArg Subtype.val zero).trans J.vecMulLinear.map_zero.symm))

theorem free [IsAlgClosed K] (fn : f ≠ 0) {b : V K} (bn : b ≠ 0) :
    ¬coordinateHyperplane f ≤ lineOf (observe a η f) b := by
  intro sub
  apply Tests.no_common (K:=K) (X:=coordinateHyperplane f) (projectedMaps a η f)
    (Nat.add_right_cancel (hyper_dim _ fn)) W.dim.le W.high b bn
  exact fun w => recover_row w (LinearMap.mem_ker.mpr (show observe a η f w.val b = 0 from sub w.property))

end WideCenter

namespace Panel
variable [IsAlgClosed K] (A : Panel a η S)
include A

theorem wide (hf : f ∈ S) (gen : PairFree a η f) (reg : RegularOutput a f)
    (four : finrank K (projectedMaps a η f) = 4) : WideCenter a η f := by
  refine ⟨four,?_⟩
  intro w wn
  by_contra! d
  have small := A.small f hf
  have X := A.data
  have rect := A.rect
  have big := Four.no_overlap rect X hf gen four small
  have test : Four.testNumber a η w.val ≤ 1 := Four.row_supported_one rect X hf w wn
  obtain ⟨u,v,all⟩ := Four.tight_labels X small w wn d 20 7 (by decide) big (by omega)
  have B : Four.Narrow a η S 5 f w :=
    ⟨X,rect,hf,reg,four,wn,projected_cap X.win X.size hf w wn,all⟩
  have empty := B.no_tests gen
  have e := (Four.tight_labels X small w wn d 19 8 (by decide) ((by decide : 19 ≤ 20).trans big)
    (by rw [empty])).1
  omega

end Panel

end
end Length39.FiveVar
#print axioms Length39.FiveVar.Panel.wide

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


/-! A symmetric first word supported in one row vanishes on a plane.
Commuting the two matrix products extends the resulting obstruction
to every projected second-conductor word through a point of that plane. -/
open High39.Planes
variable {J : Chart K} {R : Test K} {c : I → Kˣ}
variable {u v : P3 K} {b x y : V K}

def Universal (a : Square K I) (η : V K) (S : Set (V K))
    (P : Submodule K (V K)) (b : V K) : Prop :=
  ∀ f ∈ S, ∀ x ∈ P, f ⬝ᵥ x = 0 → observe a η f x b = 0

theorem swap (d : D3 (a.rescale c) η J) (p q : P3 K) (z : I → K)
    (hz : z ∈ atZ a η g) (p0 : g ⬝ᵥ (p ᵥ* J) = 0) (q0 : g ⬝ᵥ (q ᵥ* J) = 0) :
    raw (a.rescale c) η J d p * block a η z (q ᵥ* J) =
      raw (a.rescale c) η J d q * block a η z (p ᵥ* J) := by
  let A := a.rescale c
  have eq : first A η J d p * block a η z (q ᵥ* J) =
      first A η J d q * block a η z (p ᵥ* J) := by
    rw [A.rotate.exact_formula,A.rotate.exact_formula (block a η z (p ᵥ* J))]
    apply Finset.sum_congr rfl
    intro i _
    change (a.toCoefficients.beta (block a η z (q ᵥ* J)) i *
      A.toCoefficients.gamma (first A η J d p) i) • A.U i =
      (a.toCoefficients.beta (block a η z (p ᵥ* J)) i *
      A.toCoefficients.gamma (first A η J d q) i) • A.U i
    rw [block_beta _ _ hz q0,block_beta _ _ hz p0,gamma_first,gamma_first,
      ← rescale_product a η c (q ᵥ* J),← rescale_product a η c (p ᵥ* J)]
    change ((word A η J q * coordinateScale c z) i * (word A η J p * d.val) i) • A.U i =
      ((word A η J p * coordinateScale c z) i * (word A η J q * d.val) i) • A.U i
    congr 1
    simp only [Pi.mul_apply]
    ring
  change J * first A η J d p * _ = J * first A η J d q * _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,eq]

theorem across_kernel (d : D3 (a.rescale c) η J) (p w : P3 K)
    (H : Submodule K (P3 K)) (zero : ∀ u ∈ H, raw (a.rescale c) η J d u = 0)
    (u : P3 K) (hu : u ∈ H) (z : I → K) (hz : z ∈ atZ a η g)
    (gu : g ⬝ᵥ (u ᵥ* J) = 0) (h : P3 K) (hh : h ∈ H) (gh : g ⬝ᵥ (h ᵥ* J) ≠ 0) :
    (w ᵥ* raw (a.rescale c) η J d p) ᵥ* block a η z (u ᵥ* J) = 0 := by
  let k := (g ⬝ᵥ (p ᵥ* J)) / (g ⬝ᵥ (h ᵥ* J))
  have g0 : g ⬝ᵥ ((p-k • h) ᵥ* J) = 0 := by
    rw [sub_vecMul,smul_vecMul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      show k * _ = _ from div_mul_cancel₀ _ gh,sub_self]
  have eq := swap d _ _ z hz g0 gu
  rw [map_sub,map_smul,zero _ hh,smul_zero,sub_zero,zero _ hu,Matrix.zero_mul] at eq
  rw [vecMul_vecMul,eq,vecMul_zero]

namespace Panel
variable (A : Panel a η S)
include A

theorem specialize [Infinite K] (hf : f ∈ S) (g : V K) (D : Submodule K (I → K))
    (all : ∀ t : K, t ≠ 0 → f+t • g ∈ S → atZ a η (f+t • g) ≤ D) :
    atZ a η f ≤ D := by
  by_contra bad
  let Q := globalDefect a η
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.data.win.center _ hf).1
  let U := {h | h ∉ coordinateHyperplane v}
  have vf : f ∈ U := fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)
  have op : OpenLine K U := outside_open _
  let R := restrictedWedge Q v D
  have same (h : V K) (good : h ∈ U) :
      finrank K (R h).ker = finrank K (atZ a η h ⊓ D : Submodule K (I → K)) := by
    have eq := restricted_ker Q v D h (fun e => good ((dotProduct_comm _ _).trans e))
    rw [show Q = globalDefect a η from rfl,global_fibre] at eq
    rw [← eq,Submodule.finrank_map_subtype_eq]
  have small : finrank K (R f).ker ≤ 4 := by
    rw [same _ vf]
    have d := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (show atZ a η f ⊓ D ≤ atZ a η f from inf_le_left)
        (fun e => bad (e.trans inf_le_right)))
    rw [A.data.win.dim _ hf] at d
    exact Nat.le_of_lt_succ d
  let T := {h | finrank K (R h).ker ≤ 4}
  have ok : OpenLine K T := kernel_open _ _
  obtain ⟨t,tn,hs,hu,ht⟩ := (A.data.win.line.inter (op.inter ok)).line f ⟨hf,vf,small⟩ g
  change finrank K (R (f+t • g)).ker ≤ 4 at ht
  rw [same _ hu,inf_eq_left.mpr (all t tn hs),A.data.win.dim _ hs] at ht
  contradiction

theorem universal [Infinite K] (d : D3 (a.rescale c) η J) (p w : P3 K)
    (H : Submodule K (P3 K)) (dh : finrank K H = 2)
    (zero : ∀ u ∈ H, raw (a.rescale c) η J d u = 0) (inj : Function.Injective J.vecMulLinear) :
    Universal a η S (H.map J.vecMulLinear) (w ᵥ* raw (a.rescale c) η J d p) := by
  rintro g hg _ ⟨u,hu,rfl⟩ gu
  funext z
  let m := w ᵥ* raw (a.rescale c) η J d p
  change m ᵥ* block a η z.val (u ᵥ* J) = 0
  by_cases active : ∃ h ∈ H, g ⬝ᵥ (h ᵥ* J) ≠ 0
  · obtain ⟨h,hh,gh⟩ := active
    exact across_kernel d p w H zero u hu _ z.property gu h hh gh
  push Not at active
  have outside : ¬ H.map J.vecMulLinear ≤ Submodule.span K {u ᵥ* J} := by
    intro sub
    have le := Submodule.finrank_mono sub
    rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq,dh] at le
    by_cases non : u ᵥ* J = 0
    · rw [non,Submodule.span_zero_singleton,finrank_bot] at le;omega
    rw [finrank_span_singleton non] at le
    omega
  obtain ⟨_,⟨h,hh,rfl⟩,out⟩ := Set.not_subset.mp outside
  obtain ⟨r,rn,van⟩ := separate_row _ _ out
  have ru : r ⬝ᵥ (u ᵥ* J) = 0 := (dotProduct_comm _ _).trans
    (van _ (Submodule.mem_span_singleton_self _))
  have rh : r ⬝ᵥ (h ᵥ* J) ≠ 0 := by rw [dotProduct_comm];exact rn
  let M : (I → K) →ₗ[K] V K :=
    (vecMulBilin K K m).comp ((block a η).flip (u ᵥ* J))
  have sub : atZ a η g ≤ M.ker := by
    apply A.specialize hg r
    intro t tn _ y hy
    apply LinearMap.mem_ker.mpr
    exact across_kernel d p w H zero u hu y hy
      (by rw [add_dotProduct,smul_dotProduct,show g ⬝ᵥ (u ᵥ* J) = 0 from gu,ru,smul_zero,zero_add])
      h hh (by rw [add_dotProduct,smul_dotProduct,active _ hh,zero_add];exact smul_ne_zero tn rh)
  exact sub z.property

end Panel

end
end Length39.FiveVar
#print axioms Length39.FiveVar.Panel.universal

namespace Length39.FiveVar
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


/-! Each chart with high row ranks carries a plane that is blocked
simultaneously for all other charts along their intersections. -/
open High39.Planes
variable {b x y : V K}

namespace Panel
variable [IsAlgClosed K] (A : Panel a η S)
include A

set_option maxHeartbeats 275000 in
theorem plane (hf : f ∈ S) (high : WideCenter a η f) :
    ∃ b : V K, b ≠ 0 ∧ ∃ P : Submodule K (V K),
      finrank K P = 2 ∧ P ≤ coordinateHyperplane f ∧ Universal a η S P b := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.data.win.center f hf
  let g := a.rescale c
  let Q := FiveFour.Row g η J
  have size : finrank K (Z3 g η J) = 5 :=
    (projected_dimension _ _ _ _ _ _ rd fn).trans (A.data.win.dim _ hf)
  have nz : 0 < finrank K (D3 g η J) := A.positive f hf rd
  let _ := Module.nontrivial_of_finrank_pos nz
  obtain ⟨d,dn⟩ := exists_ne (0 : D3 g η J)
  let F := pencil g η J d
  have non : F ≠ 0 := fun e => dn (Small.pencil_faithful_six A.rect rd A.data.size
    (size.le.trans (by decide)) (e.trans (map_zero _).symm))
  have high' : HighRows g η J := high.highRows fn rd
  have sym : ∀ p q, F p q = F q p := pencil_sym _ _ _ rd.core.hη _ ⟨d,rfl⟩
  have cross (p) : F p ∈ jointSymmetrizer (family g η J) :=
    joint g η J rd.core.hη (pencil_into g η J _ ⟨d,rfl⟩ p)
  obtain ⟨p,hp,u,un,zero⟩ := singular_test F non sym
  have one := (singular_line high' (cross p) hp un zero).2
  have fp := (F p).finrank_range_add_finrank_ker
  rw [one,show finrank K (P3 K) = 3 by simp [P3]] at fp
  obtain ⟨b,⟨w,hw⟩,bn⟩ := (F p).range.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp one.ge)
  let H := (Q.flip b).ker
  have le : (F p).ker ≤ H := by
    intro v hv
    have z := range_blocked (cross p) (LinearMap.mem_ker.mp hv) (show b ∈ (F p).range from ⟨w,hw⟩)
    exact (sight_kernel (family g η J) v).ge z
  have small : H ≠ ⊤ := by
    intro top
    apply high.free fn bn
    intro x hx
    obtain ⟨v,rfl⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge hx
    have h : v ∈ H := by rw [top];exact Submodule.mem_top
    exact (observe_iff fn rd b v).mpr ((sight_kernel (family g η J) v).le h)
  have dim : finrank K (Q.flip b).ker = 2 := by
    change finrank K H = 2
    have lo := Submodule.finrank_mono le
    have hi := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr small)
    rw [finrank_top,show finrank K (P3 K) = 3 by simp [P3]] at hi
    omega
  have site : FiveFour.Section g η f b J R :=
    ⟨A.rect,rd,A.data.size,max_rescale _ _ A.data.max c,nz,size,high',bn,dim⟩
  have raw0 (v) (hv : v ∈ H) : raw g η J d v = 0 := site.zero d dn v hv
  have inj := rows_inj _ _ rd.core.hR
  refine ⟨b,bn,H.map J.vecMulLinear,?_,?_,?_⟩
  · rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq,dim]
  · rintro _ ⟨v,hv,rfl⟩
    exact (chart_image f fn J R rd.core.hR rd.hf).le ⟨_,rfl⟩
  have eb : w ᵥ* raw g η J d p = b := by
    change rowLinearEquiv (raw g η J d p) w = b at hw
    rwa [rowLinearEquiv_apply,vecMulLinear_apply] at hw
  rw [← eb]
  exact A.universal d p w H dim raw0 inj

end Panel

end
end Length39.FiveVar
#print axioms Length39.FiveVar.Panel.plane
