module

public import PolynomialFull40
public import Prolong40

@[expose] public section

/-! Binary forms, written in one affine coordinate. The ambient
degree is retained, so linear factors at infinity are allowed. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev H (K : Type*) [Field K] (n : ℕ) := degreeLT K (n+1)

abbrev times (p : K[X]) := LinearMap.mulLeft K p

abbrev piece (g : K[X]) (n : ℕ) := (H K n).map (times g)

theorem dim (K : Type*) [Field K] (n : ℕ) : finrank K (H K n) = n+1 :=
  Rank39.polynomial_dim _

theorem hom {p : K[X]} {n : ℕ} : p ∈ H K n ↔ p.natDegree ≤ n :=
  ⟨fun h => Nat.le_of_lt_succ (Rank39.polynomial_lt (by omega : 0<n+1) h),
    fun h => Rank39.polynomial_mem (Nat.lt_succ_of_le h)⟩

theorem mono {n m : ℕ} (h : n ≤ m) : H K n ≤ H K m :=
  fun _ hp => hom.mpr ((hom.mp hp).trans h)

theorem mul {n m : ℕ} {p q : K[X]} (h : p ∈ H K n) (g : q ∈ H K m) :
    p*q ∈ H K (n+m) :=
  hom.mpr (natDegree_mul_le.trans (Nat.add_le_add (hom.mp h) (hom.mp g)))

theorem xm {n : ℕ} {p : K[X]} (h : p ∈ H K n) : X*p ∈ H K (n+1) := by
  rw [mul_comm]
  exact mul h (hom.mpr (by rw [natDegree_X]))

theorem piece_mono {n m : ℕ} (g : K[X]) (h : n ≤ m) : piece g n ≤ piece g m :=
  Submodule.map_mono (mono h)

theorem piece_mul {n m : ℕ} {p q g : K[X]} (h : p ∈ H K n) (u : q ∈ piece g m) :
    p*q ∈ piece g (n+m) := by
  obtain ⟨t,ht,rfl⟩ := u
  exact ⟨p*t,mul h ht,mul_left_comm g p t⟩

theorem piece_self {n : ℕ} (g : K[X]) : g ∈ piece g n :=
  ⟨1,hom.mpr (by simp),mul_one _⟩

theorem times_inj {g : K[X]} (gn : g ≠ 0) : Function.Injective (times g) :=
  fun _ _ e => mul_left_cancel₀ gn e

theorem piece_dim {n : ℕ} {g : K[X]} (gn : g ≠ 0) :
    finrank K (piece g n) = n+1 := by
  rw [piece,← (Submodule.equivMapOfInjective _ (times_inj gn) _).finrank_eq,dim]

theorem product_degree {n m : ℕ} {p q : K[X]} (pn : p ≠ 0) (hp : p.natDegree = n)
    (h : p*q ∈ H K (n+m)) : q ∈ H K m := by
  by_cases z : q = 0
  · rw [z];exact Submodule.zero_mem _
  rw [hom,natDegree_mul pn z,hp] at h
  exact hom.mpr (by omega)

theorem shift_down {n : ℕ} {q : K[X]} (h : X*q ∈ H K (n+1)) : q ∈ H K n :=
  product_degree X_ne_zero natDegree_X (by rwa [add_comm])

theorem linear_down {n : ℕ} {q : K[X]} {s : K} (h : (X-C s)*q ∈ H K (n+1)) :
    q ∈ H K n :=
  product_degree (X_sub_C_ne_zero _) (natDegree_X_sub_C _) (by rwa [add_comm])

theorem peel [IsAlgClosed K] {n : ℕ} {p : K[X]} (hp : p ∈ H K (n+1)) (pn : p ≠ 0) :
    ∃ q ∈ H K n, q ≠ 0 ∧ (p = q ∨ ∃ s : K, p = (X-C s)*q) := by
  by_cases low : p.natDegree ≤ n
  · exact ⟨p,hom.mpr low,pn,Or.inl rfl⟩
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree pn]
    exact_mod_cast (by omega : p.natDegree ≠ 0))
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr hs
  rw [e] at hp pn
  exact ⟨q,linear_down hp,right_ne_zero_of_mul pn,Or.inr ⟨s,e⟩⟩

theorem split [IsAlgClosed K] {n m : ℕ} {p : K[X]} (hp : p ∈ H K (n+m)) (pn : p ≠ 0) :
    ∃ q ∈ H K n, q ≠ 0 ∧ p ∈ piece q m := by
  induction m generalizing p with
  | zero => exact ⟨p,hp,pn,piece_self _⟩
  | succ m ih =>
    obtain ⟨q,hq,qn,e⟩ := peel hp pn
    obtain ⟨u,hu,un,k⟩ := ih hq qn
    refine ⟨u,hu,un,?_⟩
    rcases e with rfl|⟨s,rfl⟩
    · exact piece_mono _ (Nat.le_succ _) k
    rw [add_comm m 1]
    exact piece_mul (hom.mpr (by rw [natDegree_X_sub_C])) k

theorem combine {m n : ℕ} {g q t : K[X]} (hq : q ∈ piece g m) (ht : t ∈ H K n) :
    q*t ∈ piece g (m+n) := by
  obtain ⟨p,hp,rfl⟩ := hq
  exact ⟨p*t,mul hp ht,(mul_assoc g p t).symm⟩

theorem cancel_linear [IsAlgClosed K] {d m : ℕ} {g : K[X]} (hg : g ∈ H K (d+1))
    (gn : g ≠ 0) (s : K) :
    ∃ q ∈ H K d, q ≠ 0 ∧ ∀ w : K[X], (X-C s)*w ∈ piece g (m+1) → w ∈ piece q (m+1) := by
  by_cases hz : IsRoot g s
  · obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr hz
    refine ⟨q,linear_down hg,right_ne_zero_of_mul gn,?_⟩
    rintro w ⟨v,hv,e⟩
    change (X-C s)*q*v = _ at e
    rw [mul_assoc] at e
    exact ⟨v,hv,mul_left_cancel₀ (X_sub_C_ne_zero s) e⟩
  obtain ⟨q,hq,qn,mem⟩ := split (n:=d) (m:=1) hg gn
  refine ⟨q,hq,qn,?_⟩
  rintro w ⟨v,hv,e⟩
  change g*v = (X-C s)*w at e
  have vz : IsRoot v s := by
    have h : IsRoot (g*v) s := dvd_iff_isRoot.mp ⟨w,e⟩
    change eval s (g*v) = 0 at h
    rw [eval_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hz
  obtain ⟨v',rfl⟩ := dvd_iff_isRoot.mpr vz
  rw [mul_left_comm] at e
  rw [← mul_left_cancel₀ (X_sub_C_ne_zero s) e,add_comm m 1]
  exact combine mem (linear_down hv)

theorem cancel_piece [IsAlgClosed K] {d n m : ℕ} {p g : K[X]} (hp : p ∈ H K n)
    (pn : p ≠ 0) (hg : g ∈ H K (d+n)) (gn : g ≠ 0) :
    ∃ q ∈ H K d, q ≠ 0 ∧ ∀ w ∈ H K (d+(m+1)), p*w ∈ piece g (m+1) → w ∈ piece q (m+1) := by
  induction n generalizing p g with
  | zero =>
    have eq : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hom.mp hp))
    have nz : p.coeff 0 ≠ 0 := fun h => pn (eq.trans (by rw [h,map_zero]))
    refine ⟨g,hg,gn,fun w _ he => ?_⟩
    rw [eq,C_mul'] at he
    simpa [nz] using (piece g (m+1)).smul_mem (p.coeff 0)⁻¹ he
  | succ n ih =>
    obtain ⟨t,ht,tn,e⟩ := peel hp pn
    rcases e with rfl|⟨s,rfl⟩
    · by_cases low : g.natDegree ≤ d+n
      · exact ih ht tn (hom.mpr low) gn
      obtain ⟨q,hq,qn,mem⟩ := split (n:=d+n) (m:=1) hg gn
      obtain ⟨u,hu,un,pass⟩ := ih ht tn hq qn
      refine ⟨u,hu,un,?_⟩
      rintro w hw ⟨v,hv,e⟩
      apply pass w hw
      have top : g.natDegree = d+n+1 := by have := hom.mp hg;omega
      have small : g*v ∈ H K (d+n+1+m) := by
        rw [show g*v = p*w from e,show d+n+1+m = n+(d+(m+1)) by omega]
        exact mul ht hw
      rw [← show g*v = p*w from e,add_comm m 1]
      exact combine mem (product_degree gn top small)
    obtain ⟨q,hq,qn,pass⟩ := cancel_linear (d:=d+n) (m:=m) hg gn s
    obtain ⟨u,hu,un,pass'⟩ := ih ht tn hq qn
    refine ⟨u,hu,un,fun w hw e => pass' w hw (pass _ ?_)⟩
    rwa [mul_assoc] at e


end
end Length39.Small.Forms



/-! Growth by multiplying a polynomial subspace by the binary linear forms. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U W : Submodule K K[X]}

def extend (U : Submodule K K[X]) := U ⊔ U.map (times X)

def shrink (U : Submodule K K[X]) := U ⊓ U.comap (times X)

instance finite_extend [FiniteDimensional K U] : FiniteDimensional K (extend U) := by
  unfold extend;infer_instance

instance finite_shrink [FiniteDimensional K U] : FiniteDimensional K (shrink U) :=
  Submodule.finiteDimensional_of_le (show shrink U ≤ U from inf_le_left)

theorem shrink_le : shrink U ≤ U := inf_le_left

theorem mem_shrink {p : K[X]} : p ∈ shrink U ↔ p ∈ U ∧ X*p ∈ U := Iff.rfl

theorem le_extend : U ≤ extend U := le_sup_left

theorem extend_x {p : K[X]} (h : p ∈ U) : X*p ∈ extend U :=
  (show U.map (times X) ≤ extend U from le_sup_right) ⟨_,h,rfl⟩

theorem extend_le (h : U ≤ W) (s : ∀ p ∈ U, X*p ∈ W) : extend U ≤ W := by
  apply sup_le h
  rintro _ ⟨p,hp,rfl⟩
  exact s p hp

theorem extend_mem {n : ℕ} (h : U ≤ H K n) : extend U ≤ H K (n+1) :=
  extend_le (h.trans (mono (Nat.le_succ _))) (fun _ hp => xm (h hp))

theorem shrink_mem {n : ℕ} (h : U ≤ H K (n+1)) : shrink U ≤ H K n :=
  fun _ hp => shift_down (h (mem_shrink.mp hp).2)

theorem shrink_piece {g : K[X]} {n : ℕ} (gn : g ≠ 0) :
    shrink (piece g (n+1)) ≤ piece g n := by
  intro p hp
  obtain ⟨⟨v,hv,rfl⟩,w,hw,e⟩ := mem_shrink.mp hp
  change g*w = X*(g*v) at e
  rw [mul_left_comm] at e
  exact ⟨v,shift_down ((mul_left_cancel₀ gn e) ▸ hw),rfl⟩

theorem change_dim (U : Submodule K K[X]) [FiniteDimensional K U] :
    finrank K (extend U) + finrank K (shrink U) = 2 * finrank K U := by
  have eq : U ⊓ U.map (times X) = (shrink U).map (times X) := by
    ext p
    constructor
    · rintro ⟨hp,q,hq,rfl⟩
      exact ⟨q,⟨hq,hp⟩,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq.2,_,hq.1,rfl⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U (U.map (times X))
  rw [eq,← (Submodule.equivMapOfInjective _ (times_inj X_ne_zero) _).finrank_eq,
    ← (Submodule.equivMapOfInjective _ (times_inj X_ne_zero) _).finrank_eq] at h
  exact h.trans (two_mul _).symm

theorem x_not_eigen {p : K[X]} (hn : p ≠ 0) (c : K) : X*p ≠ c • p := by
  rw [← C_mul']
  exact fun e => X_sub_C_ne_zero c (sub_eq_zero.mpr (mul_right_cancel₀ hn e))

theorem increase [IsAlgClosed K] (U : Submodule K K[X]) [FiniteDimensional K U]
    (pos : 1 ≤ finrank K U) : finrank K U < finrank K (extend U) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne le_extend
  intro e
  let T : Module.End K U := ((times X).domRestrict U).codRestrict U
    (fun p => (show extend U ≤ U from e.ge) (extend_x p.property))
  let _ := Submodule.nontrivial_iff_ne_bot.mpr (Submodule.one_le_finrank_iff.mp pos)
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  exact x_not_eigen (fun h => hv.2 (Subtype.ext h)) c (congrArg Subtype.val hv.apply_eq_smul)

theorem minimal [IsAlgClosed K] (U : Submodule K K[X]) [FiniteDimensional K U]
    {n d : ℕ} (dn : finrank K U = n+1) (dim : finrank K (extend U) = n+2)
    (sub : U ≤ H K (n+d)) : ∃ g ∈ H K d, g ≠ 0 ∧ U ≤ piece g n := by
  let L := U.inclusion le_extend
  let R := ((times X).domRestrict U).codRestrict (extend U) (fun p => extend_x p.property)
  have nz (p : U) (pn : p ≠ 0) (c : K) : R p ≠ c • L p :=
    fun e => x_not_eigen (fun h => pn (Subtype.ext h)) c (congrArg Subtype.val e)
  obtain ⟨v,span,step⟩ := Strings.chain (Nat.succ_pos n) L R dn dim
    (Submodule.inclusion_injective _) nz
  let g := (v 0).val
  have eq (j : ℕ) (hj : j < n+1) : (v j).val = X^j * g := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      have h : (v (j+1)).val = X*(v j).val := congrArg Subtype.val (step j (by omega))
      rw [h,ih (by omega),pow_succ',mul_assoc]
  have le : U ≤ piece g n := by
    have he := congrArg (Submodule.map U.subtype) span
    rw [Submodule.map_span,Set.image_image,Submodule.map_top,Submodule.range_subtype] at he
    conv_lhs => rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    refine ⟨X^j,hom.mpr (by rw [natDegree_X_pow];exact Nat.le_of_lt_succ hj),?_⟩
    exact (mul_comm _ _).trans (eq j hj).symm
  have gn : g ≠ 0 := by
    intro z
    have b : U ≤ ⊥ := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := le hp
      exact show g*q = 0 by rw [z,zero_mul]
    rw [bot_unique b,finrank_bot] at dn
    omega
  have mem := sub (v n).property
  rw [eq n (Nat.lt_succ_self _)] at mem
  exact ⟨g,product_degree (pow_ne_zero _ X_ne_zero) (natDegree_X_pow _) mem,gn,le⟩


end
end Length39.Small.Forms



/-! The common kernel of the polynomial moment functionals has
limited intersection with multiples of every binary cubic. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U W : Submodule K K[X]}

structure Window (U : Submodule K K[X]) : Prop where
  sub : U ≤ H K 8
  dim : finrank K U = 5
  cap : ∀ g ∈ H K 3, g ≠ 0 → ∀ W : Submodule K K[X], W ≤ U → W ≤ piece g 5 →
    finrank K W ≤ 3

namespace Window
variable (A : Window U)
include A

theorem finite : FiniteDimensional K U := Submodule.finiteDimensional_of_le A.sub

theorem no_tiny {g : K[X]} (hg : g ∈ H K 2) (gn : g ≠ 0) (inc : U ≤ piece g 6) : False := by
  let _ := A.finite
  have low := Submodule.finrank_sup_add_finrank_inf_eq U (piece g 5)
  have hi := Submodule.finrank_mono (sup_le inc (piece_mono _ (by decide : 5 ≤ 6)))
  have cap := A.cap _ (mono (by decide : 2 ≤ 3) hg) gn (U ⊓ piece g 5) inf_le_left inf_le_right
  rw [piece_dim gn] at hi low
  have := A.dim
  omega

theorem no_six [IsAlgClosed K] {g p : K[X]}
    (hg : g ∈ H K 6) (gn : g ≠ 0) (hp : p ∈ H K 4) (pn : p ≠ 0)
    (inc : ∀ w ∈ U, p*w ∈ piece g 6) : False := by
  obtain ⟨q,hq,qn,le⟩ := cancel_piece (d:=2) (m:=5) hp pn hg gn
  exact A.no_tiny hq qn (fun _ hw => le _ (A.sub hw) (inc _ hw))

theorem no_extra [IsAlgClosed K] {g p h : K[X]}
    (hg : g ∈ H K 6) (gn : g ≠ 0) (sub : piece g 2 ≤ U)
    (hp : p ∈ H K 2) (pn : p ≠ 0) (hh : h ∈ U) (v : p*h ∈ piece g 4) :
    h ∈ piece g 2 := by
  let W := piece g 2 ⊔ Submodule.span K {h}
  have ws : W ≤ U := sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr hh)
  obtain ⟨q,hq,qn,le⟩ := cancel_piece (d:=4) (m:=3) hp pn hg gn
  have inc : W ≤ piece q 4 := by
    apply sup_le
    · exact fun _ hw => le _ (A.sub (sub hw)) (piece_mul (n:=2) (m:=2) hp hw)
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (le _ (A.sub hh) v)
  obtain ⟨u,hu,un,e⟩ := split (n:=3) (m:=1) hq qn
  have cap : finrank K W ≤ 3 := by
    apply A.cap _ hu un _ ws
    intro p hp
    obtain ⟨z,hz,rfl⟩ := inc hp
    exact combine (m:=1) (n:=4) e hz
  let _ := A.finite
  let _ := Submodule.finiteDimensional_of_le ws
  have eq : W = piece g 2 := (Submodule.eq_of_le_of_finrank_le le_sup_left
    (cap.trans_eq (piece_dim gn).symm)).symm
  exact eq.le ((show Submodule.span K {h} ≤ W from le_sup_right) (Submodule.mem_span_singleton_self _))

end Window

end
end Length39.Small.Forms



/-! Choose a root of the binary quadratic argument. If the kernel of
the moment map contains no complete set of quadratic multiples, a
single restriction at this root leaves at most three dimensions. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}

def cutAt (U : Submodule K K[X]) (s : K) := U ⊓ (Rank39.sample s).ker

instance finite_cutAt [FiniteDimensional K U] {s : K} : FiniteDimensional K (cutAt U s) :=
  Submodule.finiteDimensional_of_le (show cutAt U s ≤ U from inf_le_left)

theorem cut_le {s : K} : cutAt U s ≤ U := inf_le_left

theorem cut_strict [FiniteDimensional K U] {s : K} {p : K[X]} (hp : p ∈ U)
    (live : p.eval s ≠ 0) : finrank K (cutAt U s) < finrank K U :=
  Submodule.finrank_lt_finrank_of_lt ⟨cut_le,fun h => live (h hp).2⟩

theorem choose_point [Infinite K] (non : U ≠ ⊥) :
    ∃ s : K, ∃ p ∈ U, p.eval s ≠ 0 := by
  obtain ⟨p,hp,pn⟩ := U.ne_bot_iff.mp non
  by_contra! h
  exact pn (Polynomial.funext fun s => (h s p hp).trans eval_zero.symm)

theorem extend_shrink : extend (shrink U) ≤ U :=
  extend_le shrink_le (fun _ h => (mem_shrink.mp h).2)

theorem shrink_cut {s : K} : shrink (cutAt U s) ≤ cutAt (shrink U) s :=
  fun _ hp => ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2⟩

theorem Window.ample_cut [IsAlgClosed K] (A : Window U) (none : shrink (shrink U) = ⊥) :
    ∃ s : K, 3 * finrank K (cutAt U s) ≤ finrank K (extend (extend (cutAt U s))) + 3 := by
  let _ := A.finite
  have d := A.dim
  have l : finrank K (shrink U) ≤ 2 := by
    have t := change_dim (shrink U)
    rw [none,finrank_bot] at t
    have := Submodule.finrank_mono (extend_shrink (U:=U))
    omega
  have choose : ∃ s : K, finrank K (cutAt U s) ≤ 4 ∧ finrank K (shrink (cutAt U s)) ≤ 1 := by
    by_cases empty : shrink U = ⊥
    · obtain ⟨s,p,hp,h⟩ := choose_point (U:=U) (Submodule.one_le_finrank_iff.mp (by omega))
      have hi := Submodule.finrank_mono (shrink_cut (U:=U) (s:=s) |>.trans cut_le)
      rw [empty,finrank_bot] at hi
      have := cut_strict hp h
      exact ⟨s,by omega,by omega⟩
    obtain ⟨s,p,hp,h⟩ := choose_point empty
    have hi := Submodule.finrank_mono (shrink_cut (U:=U) (s:=s))
    have lt := cut_strict hp h
    have lt' := cut_strict (shrink_le hp) h
    exact ⟨s,by omega,by omega⟩
  obtain ⟨s,cap,tiny⟩ := choose
  refine ⟨s,?_⟩
  let V := cutAt U s
  change finrank K V ≤ 4 at cap
  change finrank K (shrink V) ≤ 1 at tiny
  change 3 * finrank K V ≤ finrank K (extend (extend V)) + 3
  have diff := change_dim V
  by_cases pos : 1 ≤ finrank K V
  · have lo := increase V pos
    have lo' := increase (extend V) (by omega)
    by_contra! h
    have dv : finrank K V = 4 := by omega
    have sub : V ≤ U := cut_le
    obtain ⟨g,hg,gn,inc⟩ := minimal (extend V) (n:=6) (d:=3) (by omega)
      (by omega) (extend_mem (sub.trans A.sub))
    have bound := A.cap g hg gn V sub (fun p hp =>
      shrink_piece (n:=5) gn ⟨inc (le_extend hp),inc (extend_x hp)⟩)
    omega
  omega

theorem contains_piece {g : K[X]} (h : g ∈ shrink (shrink U)) : piece g 2 ≤ U := by
  rintro _ ⟨p,hp,rfl⟩
  have e := congrArg Subtype.val (mon_sum (⟨p,hp⟩ : ↥(degreeLT K 3)))
  change g*p ∈ U
  change p = _ at e
  rw [e,Submodule.coe_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [Submodule.coe_smul_of_tower,mon_val i.isLt,mul_smul_comm]
  apply U.smul_mem
  fin_cases i
  · simpa using (show g ∈ U from h.1.1)
  · simpa [mul_comm] using (show X*g ∈ U from h.1.2)
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using (show X*(X*g) ∈ U from h.2.2)

theorem piece_cut [IsAlgClosed K] {g : K[X]} (gn : g ≠ 0) :
    ∃ s : K, 3 * finrank K (cutAt (piece g 2) s) + finrank K (shrink (shrink (piece g 2))) ≤
      finrank K (extend (extend (cutAt (piece g 2) s))) + 3 := by
  let J := piece g 2
  have d : finrank K J = 3 := piece_dim gn
  have cap : finrank K (shrink (shrink J)) ≤ 1 := by
    have sub : shrink (shrink J) ≤ piece g 0 := by
      apply le_trans _ (shrink_piece gn)
      exact fun _ h => ⟨shrink_piece (n:=1) gn h.1,shrink_piece (n:=1) gn h.2⟩
    exact (Submodule.finrank_mono sub).trans_eq (piece_dim gn)
  obtain ⟨s,p,hp,h⟩ := choose_point (U:=J) (Submodule.one_le_finrank_iff.mp (by omega))
  refine ⟨s,?_⟩
  let V := cutAt J s
  change 3 * finrank K V + finrank K (shrink (shrink J)) ≤ finrank K (extend (extend V)) + 3
  have hi : finrank K V < finrank K J := cut_strict hp h
  by_cases pos : 1 ≤ finrank K V
  · have lo := increase V pos
    have lo' := increase (extend V) (by omega)
    omega
  omega


end
end Length39.Small.Forms



/-! A relation of degree two in a list of forms is written as a
three-entry row. A complete block of quadratic multiples can be
discarded when testing the symmetry of several such rows. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}

def relation (r : Fin 3 → K[X]) := r 0 + X*r 1 + X^2*r 2 = 0

def specialize (s : K) (r : Fin 3 → K[X]) := r 0 + s • r 1 + s^2 • r 2

theorem spec_mem {r : Fin 3 → K[X]} (h : ∀ i, r i ∈ U) (s : K) :
    specialize s r ∈ U :=
  U.add_mem (U.add_mem (h 0) (U.smul_mem _ (h 1))) (U.smul_mem _ (h 2))

theorem spec_zero {r : Fin 3 → K[X]} (h : relation r) (s : K) :
    eval s (specialize s r) = 0 := by
  have e := congrArg (eval s) h
  simpa [specialize,eval_smul] using e

def quad (a b c : K) : K[X] := C a + X*C b + X^2*C c

theorem quad_mem (a b c : K) : quad a b c ∈ H K 2 := by
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact hom.mpr (by simp)
    exact xm (hom.mpr (by simp))
  exact mul (n:=2) (m:=0) (hom.mpr (by rw [natDegree_X_pow])) (hom.mpr (by simp))

theorem quad_eval (a b c s : K) : eval s (quad a b c) = a+s*b+s^2*c := by
  simp only [quad,eval_add,eval_mul,eval_pow,eval_X,eval_C]

theorem quad_zero {a b c : K} (h : quad a b c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) h
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  simp [quad,coeff_add,coeff_X_pow,coeff_X] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

theorem piece_relation {r : Fin 3 → K[X]} {g : K[X]} (h : ∀ i, r i ∈ piece g 2) :
    r 0 + X*r 1 + X^2*r 2 ∈ piece g 4 := by
  have low : X ∈ H K 2 := hom.mpr (by simp)
  have top : X^2 ∈ H K 2 := hom.mpr (by rw [natDegree_X_pow])
  exact Submodule.add_mem _ (Submodule.add_mem _ (piece_mono _ (by decide : 2 ≤ 4) (h 0))
    (piece_mul (n:=2) (m:=2) low (h 1))) (piece_mul (n:=2) (m:=2) top (h 2))

theorem row_quotient {r : Fin 3 → K[X]} (rel : relation r) {g h k : K[X]}
    (a b : Fin 3 → K) (off : ∀ i, r i - a i • h - b i • k ∈ piece g 2) :
    quad (a 0) (a 1) (a 2)*h + quad (b 0) (b 1) (b 2)*k ∈ piece g 4 := by
  have e := piece_relation (r:=fun i => r i - a i • h - b i • k) off
  have neg := (piece g 4).neg_mem e
  convert neg using 1
  unfold quad
  simp only [← C_mul']
  unfold relation at rel
  linear_combination rel

theorem spec_quotient {r : Fin 3 → K[X]} {g h k : K[X]} (s : K)
    (a b : Fin 3 → K) (off : ∀ i, r i - a i • h - b i • k ∈ piece g 2) :
    specialize s r - eval s (quad (a 0) (a 1) (a 2)) • h -
      eval s (quad (b 0) (b 1) (b 2)) • k ∈ piece g 2 := by
  have e := spec_mem (r:=fun i => r i - a i • h - b i • k) off s
  convert e using 1
  rw [quad_eval,quad_eval]
  simp only [specialize,add_smul,mul_smul,smul_sub]
  abel


end
end Length39.Small.Forms



/-! Outside a full three-space of quadratic multiples, two specialized
relations are always proportional. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U J : Submodule K K[X]} {g h k : K[X]}

abbrev plus (J : Submodule K K[X]) (h : K[X]) := J ⊔ Submodule.span K {h}

theorem join_in {v : K[X]} (hv : v ∈ plus J h) :
    ∃ a : K, v - a • h ∈ J := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨a,by simpa using hx⟩

theorem join_self : h ∈ plus J h :=
  (show Submodule.span K {h} ≤ plus J h from le_sup_right) (Submodule.mem_span_singleton_self _)

theorem join_dim [FiniteDimensional K J] (off : h ∉ J) :
    finrank K (plus J h) = finrank K J + 1 := by
  have lo := Submodule.finrank_lt_finrank_of_lt (show J < plus J h from
    ⟨le_sup_left,fun e => off (e join_self)⟩)
  have nz : h ≠ 0 := fun e => off (e.symm ▸ J.zero_mem)
  have hi := Submodule.finrank_sup_add_finrank_inf_eq J (Submodule.span K {h})
  change finrank K (plus J h) + _ = _ at hi
  rw [finrank_span_singleton nz] at hi
  omega

theorem no_smul (off : h ∉ J) {c : K} (hc : c • h ∈ J) : c = 0 := by
  by_contra cn
  exact off (by simpa [cn] using J.smul_mem c⁻¹ hc)

theorem independent (hn : h ∉ J) (kn : k ∉ plus J h) {a b : K}
    (inside : a • h + b • k ∈ J) : a = 0 ∧ b = 0 := by
  have low : J ≤ plus J h := le_sup_left
  have bz : b = 0 := no_smul kn (by
    simpa using (plus J h).sub_mem (low inside) ((plus J h).smul_mem a join_self))
  rw [bz,zero_smul,add_zero] at inside
  exact ⟨no_smul hn inside,bz⟩

theorem row_pair (r : Fin 3 → K[X]) (rel : relation r)
    (sub : ∀ i, r i ∈ plus (plus (piece g 2) h) k) (s : K) :
    ∃ p ∈ H K 2, ∃ q ∈ H K 2, p*h + q*k ∈ piece g 4 ∧
      specialize s r - eval s p • h - eval s q • k ∈ piece g 2 := by
  choose b hb using fun i => join_in (sub i)
  choose a ha using fun i => join_in (hb i)
  have off (i : Fin 3) : r i - a i • h - b i • k ∈ piece g 2 := by
    rw [sub_right_comm]
    exact ha i
  exact ⟨_,quad_mem _ _ _,_,quad_mem _ _ _,row_quotient rel a b off,spec_quotient s a b off⟩

namespace Window
variable [IsAlgClosed K] (A : Window U) (hg : g ∈ H K 6) (gn : g ≠ 0)
  (sub : piece g 2 ≤ U)
include A hg gn sub

theorem fixed_line {r : Fin 3 → K[X]} (rel : relation r) (hh : h ∈ U)
    (line : ∀ i, r i ∈ plus (piece g 2) h) (i : Fin 3) : r i ∈ piece g 2 := by
  choose a ha using fun j => join_in (line j)
  by_cases hn : h ∈ piece g 2
  · simpa using (piece g 2).add_mem (ha i) ((piece g 2).smul_mem (a i) hn)
  have e := row_quotient (h:=h) (k:=0) (g:=g) rel a (fun _ => 0)
    (fun j => by simpa using ha j)
  rw [mul_zero,add_zero] at e
  have z : quad (a 0) (a 1) (a 2) = 0 :=
    by_contra fun n => hn (A.no_extra hg gn sub (quad_mem _ _ _) n hh e)
  obtain ⟨a0,a1,a2⟩ := quad_zero z
  have za : a i = 0 := by fin_cases i <;> assumption
  simpa only [za,zero_smul,sub_zero] using ha i

omit sub in
theorem no_pairs {p q x y : K[X]} (hp : p ∈ H K 2) (hq : q ∈ H K 2)
    (hx : x ∈ H K 2) (hy : y ∈ H K 2)
    (first : p*h + q*k ∈ piece g 4) (second : x*h + y*k ∈ piece g 4)
    (span : U ≤ plus (plus (piece g 2) h) k) : p*y - q*x = 0 := by
  let D := p*y - q*x
  have small : D ∈ H K 4 := (H K 4).sub_mem (mul (n:=2) (m:=2) hp hy) (mul (n:=2) (m:=2) hq hx)
  have inc : plus (plus (piece g 2) h) k ≤ (piece g 6).comap (times D) := by
    apply sup_le
    · apply sup_le
      · exact fun _ ht => piece_mul (n:=4) (m:=2) small ht
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change (p*y-q*x)*h ∈ piece g 6
      convert (piece g 6).sub_mem (piece_mul (n:=2) (m:=4) hy first)
        (piece_mul (n:=2) (m:=4) hq second) using 1
      ring
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change (p*y-q*x)*k ∈ piece g 6
    convert (piece g 6).sub_mem (piece_mul (n:=2) (m:=4) hp second)
      (piece_mul (n:=2) (m:=4) hx first) using 1
    ring
  exact by_contra fun n => A.no_six hg gn small n (fun _ ht => inc (span ht))

theorem proportional {r t : Fin 3 → K[X]} (hr : relation r) (ht : relation t)
    (sr : ∀ i, r i ∈ U) (st : ∀ i, t i ∈ U) (s : K)
    (off : specialize s r ∉ piece g 2) : specialize s t ∈ plus (piece g 2) (specialize s r) := by
  let J := piece g 2
  let h := specialize s r
  let k := specialize s t
  have hn : h ∉ J := off
  by_contra kn
  have small : plus (plus J h) k ≤ U :=
    sup_le (sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr (spec_mem sr s)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (spec_mem st s))
  have eq : plus (plus J h) k = U := by
    let _ := A.finite
    apply Submodule.eq_of_le_of_finrank_le small
    rw [join_dim (J:=plus J h) kn,join_dim hn,A.dim,show finrank K J = 3 from piece_dim gn]
  obtain ⟨p,hp,q,hq,b,c⟩ := row_pair (g:=g) (h:=h) (k:=k) r hr (fun i => eq.ge (sr i)) s
  obtain ⟨x,hx,y,hy,d,e⟩ := row_pair (g:=g) (h:=h) (k:=k) t ht (fun i => eq.ge (st i)) s
  have cq : (1-eval s p) • h + (-eval s q) • k ∈ J := by
    rw [sub_smul,one_smul,neg_smul,← sub_eq_add_neg]
    exact c
  have ex : (-eval s x) • h + (1-eval s y) • k ∈ J := by
    rw [sub_smul,one_smul,neg_smul,← add_sub_assoc,add_comm,← sub_eq_add_neg]
    exact e
  obtain ⟨one,zero⟩ := independent hn kn cq
  obtain ⟨zero',one'⟩ := independent hn kn ex
  have z := congrArg (eval s) (A.no_pairs hg gn hp hq hx hy b d eq.ge)
  rw [eval_sub,eval_mul,eval_mul,← sub_eq_zero.mp one,← sub_eq_zero.mp one',
    neg_eq_zero.mp zero,zero_mul,sub_zero,one_mul,eval_zero] at z
  exact one_ne_zero z

end Window

end
end Length39.Small.Forms



/-! Symmetric arrays of degree-two relations. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}
abbrev Array3 (K : Type*) [Field K] := Fin 3 → Fin 3 → K[X]

structure Rows (U : Submodule K K[X]) (M : Array3 K) : Prop where
  mem : ∀ i j, M i j ∈ U
  symm : ∀ i j, M i j = M j i
  rel : ∀ i, relation (M i)

theorem coefficient_mem [CharZero K] {r : Fin 3 → K[X]}
    (all : ∀ s : K, specialize s r ∈ U) (i : Fin 3) : r i ∈ U := by
  have a : r 0 ∈ U := by simpa [specialize] using all 0
  have b := all 1
  have c := all (-1)
  simp [specialize] at b c
  have mid : (2 : K) • r 1 ∈ U := by
    rw [two_smul]
    convert U.sub_mem b c using 1
    abel
  have one : r 1 ∈ U := by simpa using U.smul_mem (2 : K)⁻¹ mid
  have last : r 2 ∈ U := by simpa using U.sub_mem b (U.add_mem a one)
  fin_cases i <;> assumption

theorem scale_relation {r t : Fin 3 → K[X]} (hr : relation r) (ht : relation t)
    (a : K) : relation (fun i => r i + a • t i) := by
  unfold relation at *
  simp only [← C_mul']
  linear_combination hr + C a * ht

namespace Rows
variable {M : Array3 K} (B : Rows U M)
include B

theorem column (s : K) : relation (fun i => specialize s (M i)) := by
  have eq : (fun i => specialize s (M i)) =
      (fun i => M 0 i + s • M 1 i + s^2 • M 2 i) := by
    funext i
    rw [specialize,B.symm i 0,B.symm i 1,B.symm i 2]
  rw [eq]
  exact scale_relation (scale_relation (B.rel 0) (B.rel 1) s) (B.rel 2) (s^2)

theorem supported [CharZero K] [IsAlgClosed K] (A : Window U)
    {g : K[X]} (hg : g ∈ H K 6) (gn : g ≠ 0) (sub : piece g 2 ≤ U) :
    Rows (piece g 2) M := by
  refine ⟨?_,B.symm,B.rel⟩
  intro i j
  apply coefficient_mem _ j
  intro s
  by_contra h
  apply h
  apply A.fixed_line hg gn sub (B.column s) (spec_mem (B.mem i) s) _ i
  exact fun k => A.proportional hg gn sub (B.rel i) (B.rel k) (B.mem i) (B.mem k) s h

end Rows

end
end Length39.Small.Forms



/-! Restriction at one point gives an ordinary relation of degree two.
The remaining freedom lies in a complete space of quadratic multiples. -/
namespace Length39.Small.Forms
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K] {U : Submodule K K[X]}

abbrev relationMap (U : Submodule K K[X]) : (Fin 3 → U) →ₗ[K] K[X] :=
  U.subtype.comp (LinearMap.proj 0) +
    (times X).comp (U.subtype.comp (LinearMap.proj 1)) +
    (times (X^2)).comp (U.subtype.comp (LinearMap.proj 2))

theorem relation_range (U : Submodule K K[X]) :
    extend (extend U) ≤ (relationMap U).range := by
  let T := (relationMap U).range
  have a : U ≤ T := by
    intro p hp
    refine ⟨![⟨p,hp⟩,0,0],?_⟩
    change p + X*0 + X^2*0 = p
    simp
  have b (p : K[X]) (hp : p ∈ U) : X*p ∈ T := by
    refine ⟨![0,⟨p,hp⟩,0],?_⟩
    change 0 + X*p + X^2*0 = X*p
    simp
  apply extend_le (extend_le a b)
  intro p hp
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
  rw [mul_add]
  apply T.add_mem (b x hx)
  refine ⟨![0,0,⟨y,hy⟩],?_⟩
  change 0 + X*0 + X^2*y = X*(X*y)
  simp [pow_two,mul_assoc]

def specMap (s : K) : Array3 K →ₗ[K] (Fin 3 → K[X]) where
  toFun M i := specialize s (M i)
  map_add' := by
    intro M N
    funext i
    simp only [specialize,Pi.add_apply,smul_add]
    abel
  map_smul' := by
    intro c M
    funext i
    simp only [specialize,Pi.smul_apply,smul_add,RingHom.id_apply,smul_comm s c,smul_comm (s^2) c]

theorem zero_spec {r : Fin 3 → K[X]} (h : relation r) {s : K}
    (z : specialize s r = 0) : r 1 + (X+C s)*r 2 = 0 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero s)
  unfold specialize at z
  rw [← C_mul',← C_mul',map_pow] at z
  unfold relation at h
  linear_combination h - z

theorem x_mem {r : Fin 3 → K[X]} (h : relation r) {s : K} (z : specialize s r = 0)
    (h1 : r 1 ∈ U) (h2 : r 2 ∈ U) : X * r 2 ∈ U := by
  convert U.sub_mem (U.neg_mem h1) (U.smul_mem s h2) using 1
  rw [← C_mul']
  linear_combination zero_spec h z

theorem row_zero {r : Fin 3 → K[X]} (h : relation r) {s : K} (z : specialize s r = 0)
    (e : r 2 = 0) : r = 0 := by
  have one : r 1 = 0 := by simpa [e] using zero_spec h z
  have zero : r 0 = 0 := by simpa [specialize,e,one] using z
  funext i
  fin_cases i <;> assumption

theorem Rows.kernel {M : Array3 K} (B : Rows U M) {s : K} (z : specMap s M = 0) :
    M 2 2 ∈ shrink (shrink U) ∧ (M 2 2 = 0 → M = 0) := by
  have eq (i) : specialize s (M i) = 0 := congrFun z i
  have low (i) : M i 2 ∈ shrink U :=
    (mem_shrink.mpr ⟨B.mem i 2,x_mem (B.rel i) (eq i) (B.mem i 1) (B.mem i 2)⟩)
  constructor
  · exact mem_shrink.mpr ⟨low 2,x_mem (B.rel 2) (eq 2) ((B.symm 1 2) ▸ low 1) (low 2)⟩
  intro h
  have last := row_zero (B.rel 2) (eq 2) h
  funext i
  exact row_zero (B.rel i) (eq i) ((B.symm i 2).trans (congrFun last i))

variable {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem rows_bound [FiniteDimensional K U]
    (F : Y →ₗ[K] Array3 K) (inj : Function.Injective F) (mem : ∀ y, Rows U (F y)) (s : K) :
    finrank K Y + finrank K (extend (extend (cutAt U s))) ≤
      3 * finrank K (cutAt U s) + finrank K (shrink (shrink U)) := by
  let V := cutAt U s
  let R := (specMap s).comp F
  have inV (y : Y) (i : Fin 3) : R y i ∈ V :=
    ⟨spec_mem ((mem y).mem i) s,spec_zero ((mem y).rel i) s⟩
  let D : Y →ₗ[K] Fin 3 → V := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp R).codRestrict V (fun y => inV y i)
  have inc : D.range ≤ (relationMap V).ker := by
    rintro _ ⟨y,rfl⟩
    exact (mem y).column s
  have off (y : D.ker) : specMap s (F y.val) = 0 := by
    funext i
    exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp y.property) i)
  let B : D.ker →ₗ[K] K[X] :=
    (((LinearMap.proj 2).comp (LinearMap.proj 2)).comp F).domRestrict D.ker
  have low : B.range ≤ shrink (shrink U) := by
    rintro _ ⟨y,rfl⟩
    exact ((mem _).kernel (off y)).1
  have bi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    exact Subtype.ext (inj ((((mem _).kernel (off y)).2 hy).trans (map_zero F).symm))
  have dk := Submodule.finrank_mono low
  rw [LinearMap.finrank_range_of_inj bi] at dk
  have dt := D.finrank_range_add_finrank_ker
  have dr := (relationMap V).finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at dr
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at dr
  have im := Submodule.finrank_mono inc
  have ext := Submodule.finrank_mono (relation_range V)
  change finrank K Y + finrank K (extend (extend V)) ≤
      3 * finrank K V + finrank K (shrink (shrink U))
  omega

theorem Window.rows_three [IsAlgClosed K] [CharZero K] (A : Window U)
    (F : Y →ₗ[K] Array3 K) (inj : Function.Injective F) (mem : ∀ y, Rows U (F y)) :
    finrank K Y ≤ 3 := by
  let _ := A.finite
  by_cases none : shrink (shrink U) = ⊥
  · obtain ⟨s,cap⟩ := A.ample_cut none
    have hi := rows_bound F inj mem s
    rw [none,finrank_bot] at hi
    omega
  obtain ⟨g,hg,gn⟩ := (Submodule.ne_bot_iff _).mp none
  have sub := contains_piece hg
  have small : g ∈ H K 6 := shrink_mem (n:=6) (shrink_mem (n:=7) A.sub) hg
  obtain ⟨s,cap⟩ := piece_cut gn
  have hi := rows_bound F inj (fun y => (mem y).supported A small gn sub) s
  omega


end
end Length39.Small.Forms

#print axioms Length39.Small.Forms.Window.rows_three

