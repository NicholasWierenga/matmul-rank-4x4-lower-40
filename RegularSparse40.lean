module

public import RegularCharacter40

@[expose] public section

/-! A single live pair with small second conductor saturates both product bounds. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


theorem pair_bound (hη : η ≠ 0) (live : Live a η r)
    (small : finrank K (pairZ a η r s) ≤ 3) :
    21 ≤ finrank K (plane (words a η r) (words a η s) * B0 a η) := by
  let B := B0 a η
  let x := words a η r
  let y := words a η s
  let C := (pairDiff B x y).ker
  let P : C →ₗ[K] I → K :=
    (LinearMap.mulLeft K x⁻¹).comp
      (B.subtype.comp ((LinearMap.fst K B B).comp C.subtype))
  have left (z : C) : x * P z = z.val.1.val := by
    funext i
    change x i * ((x i)⁻¹ * z.val.1.val i) = _
    rw [mul_inv_cancel_left₀ (show x i ≠ 0 from live i)]
  have cancel {u w : I → K} (e : x*u = x*w) : u = w :=
    funext fun i => mul_left_cancel₀ (show x i ≠ 0 from live i) (congrFun e i)
  have right (z : C) : y * P z = z.val.2.val :=
    cancel (by rw [mul_left_comm,left];exact pair_left _ _ _ z)
  have sub : P.range ≤ pairZ a η r s := by
    rintro _ ⟨z,rfl⟩
    apply (plane_mem _ _ _ _).mpr
    change x * P z ∈ B ∧ y * P z ∈ B
    rw [left,right]
    exact ⟨z.val.1.property,z.val.2.property⟩
  have inj : Function.Injective P := by
    intro z w e
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [← left,← left,e]
    rw [← right,← right,e]
  have high := (Submodule.finrank_mono sub).trans small
  rw [LinearMap.finrank_range_of_inj inj] at high
  have low := Rank38.pair_size B x y
  rw [show finrank K B = 12 from b_dim a η hη] at low
  exact (show ∀ m n : ℕ, 2*12 ≤ m+n → n ≤ 3 → 21 ≤ m by omega) _ _ low high

theorem dual_orth (hη : η ≠ 0) :
    (dualTest a η).ker ≤ coordinateOrthogonal (Rank344.M a η * a.toCoefficients.gamma.range) := by
  rw [coordinateOrthogonal_mul,DualGrowth.dual_ker hη]
  intro z hz
  apply mem_conductor.mpr
  intro m hm
  have zero : gammaOut a (m*z) = 0 := mem_conductor.mp hz m hm
  rintro _ ⟨C,rfl⟩
  have eq := congrArg (matrixTracePairing C) zero
  rw [gammaOut,Fintype.linearCombination_apply,map_sum,map_zero] at eq
  simp only [map_smul,matrixTracePairing_apply,smul_eq_mul] at eq
  change a.toCoefficients.gamma C ⬝ᵥ (m*z) = 0
  rw [dotProduct_comm]
  exact eq

theorem ambient_chart {c : I → Kˣ} (rd : Ready (a.rescale c) η J R f)
    (fn : f ≠ 0) :
    atD a η f = D3 a η J := by
  ext d
  rw [mem_atD,mem_conductor]
  constructor
  · rintro h _ ⟨v,rfl⟩
    exact h (v ᵥ* J) (by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero])
  intro h x hx
  obtain ⟨v,rfl⟩ : x ∈ J.vecMulLinear.range := by
    rw [chart_image _ fn _ _ rd.core.hR rd.hf]
    exact hx
  exact h _ ⟨v,rfl⟩

theorem live_independent (hη : η ≠ 0) (live : Live a η r)
    (small : finrank K (pairZ a η r s) ≤ 3) :
    s ∉ Submodule.span K {r} := by
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  let x := words a η r
  let L := (LinearMap.mulLeft K x⁻¹).domRestrict (B0 a η)
  have eq (z : B0 a η) : x * L z = z.val := by
    funext i
    exact mul_inv_cancel_left₀ (show x i ≠ 0 from live i) _
  have inj : Function.Injective L := fun z w e =>
    Subtype.ext ((eq z).symm.trans ((congrArg (x * ·) e).trans (eq w)))
  have sub : L.range ≤ pairZ a η r (c • r) := by
    rintro _ ⟨z,rfl⟩
    apply (plane_mem _ _ _ _).mpr
    rw [map_smul,smul_mul_assoc]
    change x * L z ∈ _ ∧ c • (x * L z) ∈ _
    rw [eq]
    exact ⟨z.property,Submodule.smul_mem _ _ z.property⟩
  have low := (Submodule.finrank_mono sub).trans small
  rw [LinearMap.finrank_range_of_inj inj,b_dim _ _ hη] at low
  contradiction

theorem live_nz (hr : Fintype.card I = 39) (h : Live a η r) : r ≠ 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  exact fun e => h i (by rw [e,map_zero];rfl)

theorem dual_pair [Infinite K] (rd : Ready (a.rescale c) η J R f) (fn : f ≠ 0)
    (hr : Fintype.card I = 39) (d : finrank K (D3 (a.rescale c) η J) ≤ 3)
    (fr : f ⬝ᵥ r = 0) (fs : f ⬝ᵥ s = 0)
    (live : Live a η r) (small : finrank K (pairZ a η r s) ≤ 3) :
    finrank K (dualTest a η).range = 27 := by
  let b := a.rescale c
  have nz := live_nz hr live
  have out := live_independent rd.core.hη live small
  obtain ⟨u,eu⟩ : r ∈ J.vecMulLinear.range := by
    rw [chart_image _ fn _ _ rd.core.hR rd.hf];exact fr
  obtain ⟨v,ev⟩ : s ∈ J.vecMulLinear.range := by
    rw [chart_image _ fn _ _ rd.core.hR rd.hf];exact fs
  have ind : Independent u v := by
    refine ⟨fun h => nz (eu.symm.trans (by rw [h,map_zero])),?_⟩
    intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    exact out (Submodule.mem_span_singleton.mpr ⟨t,by rw [← eu,← map_smul,ht,ev]⟩)
  obtain ⟨p,hp⟩ := slice_exists b η J u v rd.core.h1 ind
  have unit (i) : word a η J p i ≠ 0 := by
    intro z
    apply hp.unit i
    change (a.toCoefficients.rescale c).alpha (vecMulVec η (p ᵥ* J)) i = 0
    rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
    change ((c i)⁻¹ : Kˣ).val * word a η J p i = 0
    rw [z,mul_zero]
  have eq : Rank38.triple (word a η J p) (word a η J u) (word a η J v) = M3 a η J :=
    slice_span _ _ _ _ _ _ ⟨hp.indep,hp.all,unit⟩
  have orth : M3 a η J * a.toCoefficients.gamma.range ≤ coordinateOrthogonal (B0 a η) :=
    Submodule.mul_le.mpr (fun _ hm _ hz =>
      Small.full_orth _ _ (Submodule.mul_mem_mul (M_sub _ _ _ hm) hz))
  have hi := two_direction (B0 a η) a.toCoefficients.gamma.range _ _ _ unit (eq.symm ▸ orth)
  have d' : finrank K (conductor a.toCoefficients.gamma.range (M3 a η J)) ≤ 3 := by
    rw [show conductor _ _ = D3 a η J from rfl,← ambient_chart rd fn]
    rw [atD_chart fn rd,LinearEquiv.finrank_map_eq] at d
    exact d
  rw [eq,b_dim a η rd.core.hη,a.finrank_range_gamma,hr,Fintype.card_fin,
    show word a η J u = words a η r from congrArg (words a η) eu,
    show word a η J v = words a η s from congrArg (words a η) ev] at hi
  let M := plane (words a η r) (words a η s)
  have sub : M ≤ Rank344.M a η := by
    apply Submodule.span_le.mpr
    simp [Set.insert_subset_iff,words_mem]
  have le : M * a.toCoefficients.gamma.range ≤ Rank344.M a η * a.toCoefficients.gamma.range :=
    Submodule.mul_le.mpr (fun _ h _ k => Submodule.mul_mem_mul (sub h) k)
  have bound := Submodule.finrank_mono (dual_orth (a:=a) rd.core.hη)
  rw [finrank_coordinateOrthogonal,hr] at bound
  have size := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [finrank_fintype_fun_eq_card,hr] at size
  have lower := Submodule.finrank_mono le
  apply le_antisymm (dual27 rd.core.hη hr)
  change finrank K (conductor (B0 a η) M) ≤ 3 at small
  change 2 * 12 + 3 * (4*4) ≤ 39 + finrank K (M * a.toCoefficients.gamma.range) +
    finrank K (conductor (B0 a η) M) + _ at hi
  omega

theorem sparse_open [Infinite K] (thin : ¬ PairRich a η) :
    ∃ U : Set (V K), OpenLine K U ∧ U.Nonempty ∧ ∀ f ∈ U,
      ∃ r s, Live a η r ∧ s ≠ 0 ∧ f ⬝ᵥ r = 0 ∧ f ⬝ᵥ s = 0 ∧ finrank K (pairZ a η r s) ≤ 3 := by
  unfold PairRich at thin
  push Not at thin
  obtain ⟨r,hr,s,sn,small⟩ := thin
  obtain ⟨g,gn,gr,gs,_⟩ := triple_perp r s 0
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ gn
  let x := (rowProject t).flip r
  let y := (rowProject t).flip s
  have fx : x g = r := by
    change (t ⬝ᵥ g) • r - (g ⬝ᵥ r) • t = _
    rw [ht,gr,one_smul,zero_smul,sub_zero]
  have fy : y g = s := by
    change (t ⬝ᵥ g) • s - (g ⬝ᵥ s) • t = _
    rw [ht,gs,one_smul,zero_smul,sub_zero]
  let A := (globalDefect a η).flip.comp x
  let B := (globalDefect a η).flip.comp y
  let J : V K →ₗ[K] (I → K) →ₗ[K] (QuotB a η × QuotB a η) :=
    { toFun := fun f => (A f).prod (B f)
      map_add' := by intros;rw [map_add,map_add];rfl
      map_smul' := by intros;rw [map_smul,map_smul];rfl }
  have eq (f) : (J f).ker = pairZ a η (x f) (y f) := by
    ext z
    rw [pairZ,plane_mem]
    exact ⟨fun h => ⟨(Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst (LinearMap.mem_ker.mp h)),
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd (LinearMap.mem_ker.mp h))⟩,
      fun h => LinearMap.mem_ker.mpr (Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr h.1)
        ((Submodule.Quotient.mk_eq_zero _).mpr h.2))⟩
  let L (i : I) := ((LinearMap.proj i).comp ((words a η).comp x)).ker
  obtain ⟨U,op,ne,live⟩ := finite_inter (fun i => {v | v ∉ L i}) (fun i => outside_open _)
    (fun i => ⟨g,fun h => hr i (fx ▸ (show words a η (x g) i = 0 from h))⟩)
  have test : finrank K (J g).ker ≤ 3 := by rw [eq,fx,fy];exact Nat.le_of_lt_succ small
  have full := (kernel_open J 3).inter (Algebraic.linear y).outside
  have active : y g ≠ 0 := fy.trans_ne sn
  refine ⟨_,op.inter full,meet_open _ _ op full ne ⟨g,test,active⟩,?_⟩
  rintro f ⟨hf,hj,hy⟩
  have orth (v) : f ⬝ᵥ rowProject t f v = 0 := by
    change f ⬝ᵥ ((t ⬝ᵥ f) • v - (f ⬝ᵥ v) • t) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm t f,mul_comm,sub_self]
  exact ⟨x f,y f,fun i h => live f hf i h,hy,orth _,orth _,(eq f) ▸
    (show finrank K (J f).ker ≤ 3 from hj)⟩

theorem sparse_saturation [Infinite K] (G : Data a η S 3) (thin : ¬ PairRich a η)
    (charts : ∀ U, OpenLine K U → U.Nonempty → ∃ f ∈ U ∩ S, ∃ c J R,
      Ready (a.rescale c) η J R f ∧ finrank K (D3 (a.rescale c) η J) ≤ 3) :
    finrank K (fullZ a η) = 3 ∧ finrank K (dualTest a η).range = 27 := by
  obtain ⟨U,op,ne,ok⟩ := sparse_open thin
  obtain ⟨f,⟨hu,hf⟩,c,J,R,rd,d⟩ := charts U op ne
  obtain ⟨r,s,live,sn,fr,fs,small⟩ := ok f hu
  have lower := pair_lower G.win hf r s (live_nz G.size live) sn fr fs
  have sub : fullZ a η ≤ pairZ a η r s := by
    intro z hz
    have all := (fullZ_iff _ _ G.win.prep.hη _).mp hz
    exact (plane_mem _ _ _ _).mpr ⟨all r,all s⟩
  have hi := Submodule.finrank_mono sub
  exact ⟨by omega,dual_pair rd (G.win.center _ hf).1 G.size d fr fs live small⟩

end
end Length39.Three

#print axioms Length39.Three.sparse_saturation

