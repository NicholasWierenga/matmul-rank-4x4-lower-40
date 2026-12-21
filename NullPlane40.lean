module

public import JumpFour39
public import SharpLines40
public import QuietTwo40
public import Multiplicity39
public import NoFive40
public import DualFirst40

@[expose] public section

/-! Rank growth along flags of centers, via the fibers of the defect
operator in the case of three projected and zero full dimensions. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K) (S : Set (V K))


structure NullBand : Prop where
  open' : ∀ f ∈ S, ∀ g ∈ S, Set.Finite {t : K | f+t • g ∉ S}
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0
  dim : ∀ f ∈ S, finrank K (fibre Q f) = 3
  core : finrank K Q.ker = 0

variable {Q v S}
namespace NullBand
variable (A : NullBand Q v S)
include A

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem cut (P : Submodule K (V K)) : NullBand Q v (S ∩ (P : Set (V K))) := by
  refine ⟨?_,fun f h => A.good f h.1,fun f h => A.dim f h.1,A.core⟩
  intro f hf g hg
  exact (A.open' f hf.1 g hg.1).subset
    (fun t ht e => ht ⟨e,P.add_mem hf.2 (P.smul_mem _ hg.2)⟩)

omit [FiniteDimensional K Y] in
theorem specialize_many [Infinite K] (f : V K) (hf : f ∈ S) (g : V K) (hg : g ∈ S)
    (bad : Set K) (fin : bad.Finite)
    (L : Submodule K X) (sub : ∀ t : K, t ∉ bad → f+t • g ∈ S → fibre Q (f+t • g) ≤ L) :
    fibre Q f ≤ L := by
  by_contra h
  have strict : fibre Q f ⊓ L < fibre Q f := lt_of_le_not_ge inf_le_left
    (fun e => h (e.trans inf_le_right))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  rw [A.dim f hf,← restricted_ker Q v L f (A.good f hf),Submodule.finrank_map_subtype_eq] at low
  let T := restrictedWedge Q v L
  let M := {x : V K | finrank K (T x).ker ≤ 2}
  have op : OpenLine K M := kernel_open T 2
  obtain ⟨c,hc⟩ := (fin.union ((A.open' f hf g hg).union (op f (show finrank K (T f).ker ≤ 2 by unfold T;omega) g))).exists_notMem
  have cn : c ∉ bad := fun h => hc (Or.inl h)
  have good : f+c • g ∈ S := by_contra (fun h => hc (Or.inr (Or.inl h)))
  have inM : f+c • g ∈ M := by_contra (fun h => hc (Or.inr (Or.inr h)))
  have hi := restricted_ker Q v L _ (A.good _ good)
  rw [inf_eq_left.mpr (sub c cn good)] at hi
  have dim := A.dim _ good
  rw [← hi,Submodule.finrank_map_subtype_eq] at dim
  have z : 3 ≤ 2 := dim.ge.trans inM
  omega

omit [FiniteDimensional K Y] in
theorem values_dim (f : V K) (hf : f ∈ S) : finrank K (values Q v f) + finrank K Q.ker = 3 := by
  have h := fibre_size Q f v (A.good _ hf)
  rw [A.dim _ hf] at h
  unfold values
  omega


variable [Infinite K]

omit [FiniteDimensional K Y] in
theorem simultaneous (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0)
    (f : V K) (hf : f ∈ S) :
    values Q v f ≤ (generated Q S).map (Q.flip u) := by
  let L := ((generated Q S).map (Q.flip u)).comap (Q.flip v)
  have good (g : V K) (hg : g ∈ S) (gu : g ⬝ᵥ u ≠ 0) : fibre Q g ≤ L := by
    intro x hx
    change Q x v ∈ (generated Q S).map (Q.flip u)
    rw [fibre_value Q g x hx u gu v]
    exact Submodule.smul_mem _ _ ⟨x,fibre_in _ _ hg hx,rfl⟩
  have sub : fibre Q f ≤ L := by
    by_cases fn : f ⬝ᵥ u = 0
    · apply A.specialize_many f hf h hh {0} (Set.finite_singleton _)
      intro t tn ht
      apply good _ ht
      rw [add_dotProduct,smul_dotProduct,fn,zero_add]
      exact smul_ne_zero (show t ≠ 0 from tn) hu
    exact good f hf fn
  rintro _ ⟨x,hx,rfl⟩
  exact sub hx

omit [FiniteDimensional K Y] in
theorem all_in (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0)
    (w : V K) :
    generated Q S ≤ ((generated Q S).map (Q.flip u)).comap (Q.flip w) := by
  apply iSup_le
  intro f x hx
  change Q x w ∈ (generated Q S).map (Q.flip u)
  rw [fibre_value Q f.val x hx v (A.good _ f.property) w]
  exact Submodule.smul_mem _ _ (A.simultaneous u h hh hu _ f.property ⟨x,hx,rfl⟩)


omit [FiniteDimensional K Y] in
theorem along (u : V K) (h : V K) (hh : h ∈ S) (hu : h ⬝ᵥ u ≠ 0) :
    valueSpan Q v S ≤ (generated Q S).map (Q.flip u) :=
  Submodule.map_le_iff_le_comap.mpr (A.all_in u h hh hu v)

theorem grow (P : Submodule K (V K)) (h : V K) (hh : h ∈ S) (out : h ∉ P) :
    finrank K (generated Q (S ∩ (P : Set (V K)))) + finrank K (valueSpan Q v S) ≤
      finrank K (generated Q S) := by
  obtain ⟨u,hu,van⟩ := separate_row P h out
  let G := generated Q S
  let L := (Q.flip u).domRestrict G
  have le : generated Q (S ∩ (P : Set (V K))) ≤ L.ker.map G.subtype := by
    apply iSup_le
    intro f x hx
    exact ⟨⟨x,fibre_in Q f.val f.property.1 hx⟩,hx u (van _ f.property.2),rfl⟩
  have hi : valueSpan Q v S ≤ L.range := by
    unfold L
    rw [LinearMap.range_domRestrict]
    exact A.along u h hh hu
  have low := Submodule.finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at low
  exact (Nat.add_le_add low (Submodule.finrank_mono hi)).trans_eq
    ((Nat.add_comm _ _).trans L.finrank_range_add_finrank_ker)




open Band
theorem grow_to {P R : Submodule K (V K)} (sub : P ≤ R) (f : V K) (hf : f ∈ S)
    (fr : f ∈ R) (out : f ∉ P) :
    finrank K (generated Q (S ∩ (P : Set (V K)))) +
      finrank K (valueSpan Q v (S ∩ (R : Set (V K)))) ≤
      finrank K (generated Q (S ∩ (R : Set (V K)))) := by
  have h := (A.cut R).grow P f ⟨hf,fr⟩ out
  rwa [show S ∩ (R : Set (V K)) ∩ (P : Set (V K)) = S ∩ (P : Set (V K)) by
    ext g; exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,sub x.2⟩,x.2⟩⟩] at h

variable {P : Submodule K (V K)}
theorem step (op : OpenLine K S) (ne : S.Nonempty) (dp : finrank K P ≤ 3)
    (b : ℕ) (hb : b ≤ finrank K (valueSpan Q v S))
    (low : b ≤ finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) + 1) :
    ∃ R : Submodule K (V K), finrank K R = finrank K P + 1 ∧
      b ≤ finrank K (valueSpan Q v (S ∩ (R : Set (V K)))) ∧
      finrank K (generated Q (S ∩ (P : Set (V K)))) + b ≤
        finrank K (generated Q (S ∩ (R : Set (V K)))) := by
  let W := valueSpan Q v (S ∩ (P : Set (V K)))
  have pick : ∃ f ∈ S, f ∉ P ∧ (finrank K W < b → ¬values Q v f ≤ W) := by
    by_cases small : finrank K W < b
    · obtain ⟨f,hf,h⟩ := strict_value (Q:=Q) (v:=v) (S:=S) W (small.trans_le hb)
      exact ⟨f,hf,fun fp => h (in_values ⟨hf,fp⟩),fun _ => h⟩
    obtain ⟨f,hf,out⟩ := escape op ne dp
    exact ⟨f,hf,out,fun h => (small h).elim⟩
  obtain ⟨f,hf,out,bad⟩ := pick
  let R := P ⊔ Submodule.span K {f}
  let U := valueSpan Q v (S ∩ (R : Set (V K)))
  have sub : P ≤ R := le_sup_left
  have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
    (Submodule.subset_span (Set.mem_singleton f))
  have wu : W ≤ U := values_mono (fun _ h => ⟨h.1,sub h.2⟩)
  have big : b ≤ finrank K U := by
    by_contra! h
    have small := (Submodule.finrank_mono wu).trans_lt h
    have nw : ¬U ≤ W := fun e => bad small ((in_values
      (show f ∈ S ∩ (R : Set (V K)) from ⟨hf,fr⟩)).trans e)
    have hi := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge wu nw)
    change b ≤ finrank K W + 1 at low
    omega
  exact ⟨R,Submodule.finrank_sup_span_singleton out,big,
    (Nat.add_le_add_left big _).trans (A.grow_to sub f hf fr out)⟩


theorem lower (op : OpenLine K S) (ne : S.Nonempty) (b : ℕ) (bb : 4 ≤ b) (bt : b ≤ 5)
    (hb : b ≤ finrank K (valueSpan Q v S)) :
    7 + b + finrank K (valueSpan Q v S) ≤ finrank K (generated Q S) := by
  obtain ⟨f,hf⟩ := ne
  have sn : S.Nonempty := ⟨f,hf⟩
  let P := Submodule.span K {f}
  have dp : finrank K P = 1 :=
    finrank_span_singleton (show f ≠ 0 from fun h => A.good f hf (by rw [h,zero_dotProduct]))
  have low := Submodule.finrank_mono (in_values (Q:=Q) (v:=v)
    (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.subset_span (Set.mem_singleton _)⟩))
  have valdim := A.values_dim f hf
  have core := A.core
  obtain ⟨R,dr,vr,sr⟩ := A.step op sn (show finrank K P ≤ 3 by omega) 4 (bb.trans hb) (by omega)
  have hr := Submodule.finrank_mono (fibre_in Q f
    (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.subset_span (Set.mem_singleton _)⟩))
  rw [A.dim f hf] at hr
  obtain ⟨U,du,_,su⟩ := A.step op sn (show finrank K R ≤ 3 by omega) b hb (by omega)
  obtain ⟨g,hg,gu⟩ := escape op sn (show finrank K U ≤ 3 by omega)
  have := A.grow U g hg gu
  omega

theorem line_bound (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (five : 5 ≤ finrank K (valueSpan Q v S)) (dp : finrank K P ≤ 2) :
    finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ 4 := by
  by_contra! large
  obtain ⟨f,hf,_⟩ := strict_value (Q:=Q) (v:=v) (S:=S ∩ (P : Set (V K))) ⊥
    (by rw [finrank_bot]; omega)
  obtain ⟨g,hg,ne'⟩ := strict_value (Q:=Q) (v:=v) (S:=S ∩ (P : Set (V K))) (values Q v f)
    (by have := A.values_dim f hf.1;have := A.core; omega)
  have lo := (A.cut P).grow (Submodule.span K {f}) g hg (outside ne')
  have sub := Submodule.finrank_mono (fibre_in Q f
    (show f ∈ S ∩ (P : Set (V K)) ∩ (Submodule.span K {f} : Set (V K)) from
      ⟨hf,Submodule.subset_span (Set.mem_singleton f)⟩))
  rw [A.dim f hf.1] at sub
  obtain ⟨U,du,_,su⟩ := A.step op ne (show finrank K P ≤ 3 by omega) 5 five (by omega)
  obtain ⟨h,hh,hu⟩ := escape op ne (show finrank K U ≤ 3 by omega)
  have := A.grow U h hh hu
  omega

end NullBand
end
end High39

/-! A flag carrying distinct value spaces gains exactly one
value dimension at each step, by interpolation along projective lines. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}

namespace NullBand
variable [Infinite K] (A : NullBand Q v S)
include A

variable (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (five : 5 ≤ finrank K (valueSpan Q v S))
include op ne cap five
open Band

theorem projective {f g : V K} (hf : f ∈ S) (hg : g ∈ S)
    (out : ¬values Q v g ≤ values Q v f) {h : V K} (hh : h ∈ S)
    (join : h ∈ (Submodule.span K {f} ⊔ Submodule.span K {g} : Submodule K (V K))) :
    values Q v h ≤ values Q v f ⊔ values Q v g := by
  let P := Submodule.span K {f} ⊔ Submodule.span K {g}
  let U := valueSpan Q v (S ∩ (P : Set (V K)))
  have big : values Q v f < values Q v f ⊔ values Q v g :=
    lt_of_le_not_ge le_sup_left (fun back => out (le_sup_right.trans back))
  have sub : values Q v f ⊔ values Q v g ≤ U := by
    refine sup_le (in_values ⟨hf,?_⟩) (in_values ⟨hg,?_⟩)
    · exact (le_sup_left : Submodule.span K {f} ≤ P) (Submodule.subset_span (Set.mem_singleton f))
    exact (le_sup_right : Submodule.span K {g} ≤ P) (Submodule.subset_span (Set.mem_singleton g))
  have dp : finrank K P ≤ 2 := by
    unfold P
    rw [Submodule.finrank_sup_span_singleton (outside out),
      finrank_span_singleton (show f ≠ 0 from fun e => A.good f hf (by rw [e,zero_dotProduct]))]
  have high : finrank K U ≤ 4 := A.line_bound op ne cap five dp
  have low := Submodule.finrank_lt_finrank_of_lt big
  have val := A.values_dim f hf
  have core := A.core
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact (in_values (show h ∈ S ∩ (P : Set (V K)) from ⟨hh,join⟩)).trans eq.ge

theorem spread {P : Submodule K (V K)} (live : (S ∩ (P : Set (V K))).Nonempty)
    {f : V K} (hf : f ∈ S) (out : ¬values Q v f ≤ valueSpan Q v (S ∩ (P : Set (V K)))) :
    valueSpan Q v (S ∩ ((P ⊔ Submodule.span K {f} : Submodule K (V K)) : Set (V K))) ≤
      valueSpan Q v (S ∩ (P : Set (V K))) ⊔ values Q v f := by
  obtain ⟨g,hg,gp⟩ := live
  let W := valueSpan Q v (S ∩ (P : Set (V K)))
  apply values_le
  rintro x ⟨hx,xp⟩
  obtain ⟨p,hp,y,hy,rfl⟩ := Submodule.mem_sup.mp xp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  let B := {t : K | g+t • p ∉ S}
  let D := insert (0 : K) ((fun t : K => t⁻¹) '' B)
  have fin : D.Finite := ((op g hg p).image (fun t : K => t⁻¹)).insert 0
  apply Submodule.map_le_iff_le_comap.mpr
  apply A.specialize_many _ hx g hg D fin
  intro t ht hgood
  have tn : t ≠ 0 := fun e => ht (Or.inl e)
  let u := g + t⁻¹ • p
  have hu : u ∈ S := by_contra (fun h => ht (Or.inr ⟨t⁻¹,h,inv_inv t⟩))
  have up : u ∈ P := P.add_mem gp (P.smul_mem _ hp)
  have us : values Q v u ≤ W := in_values ⟨hu,up⟩
  have inside : p + c • f + t • g ∈
      (Submodule.span K {u} ⊔ Submodule.span K {f} : Submodule K (V K)) := by
    refine Submodule.mem_sup.mpr ⟨t • u,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,
      c • f,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,?_⟩
    unfold u
    rw [smul_add,smul_inv_smul₀ tn]
    abel
  have proj := A.projective op ne cap five hu hf (fun e => out (e.trans us)) hgood inside
  exact Submodule.map_le_iff_le_comap.mp (proj.trans (sup_le (us.trans le_sup_left) le_sup_right))

theorem climb (n : ℕ) (hn : n+3 ≤ finrank K (valueSpan Q v S)) :
    ∃ P : Submodule K (V K), finrank K P = n+1 ∧ (S ∩ (P : Set (V K))).Nonempty ∧
      finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ n+3 := by
  induction n with
  | zero =>
    obtain ⟨f,hf⟩ := ne
    let P := Submodule.span K {f}
    have dp : finrank K P = 1 :=
      finrank_span_singleton (show f ≠ 0 from fun h => A.good f hf (by rw [h,zero_dotProduct]))
    refine ⟨P,dp,⟨f,hf,Submodule.subset_span (Set.mem_singleton _)⟩,?_⟩
    have sub : valueSpan Q v (S ∩ (P : Set (V K))) ≤ values Q v f := by
      apply values_le
      rintro g ⟨hg,gp⟩
      exact by_contra (fun h => outside h gp)
    have := Submodule.finrank_mono sub
    have := A.values_dim f hf
    have := A.core
    omega
  | succ n ih =>
    obtain ⟨P,dp,live,low⟩ := ih (by omega)
    obtain ⟨f,hf,out⟩ := strict_value (Q:=Q) (v:=v) (S:=S) (valueSpan Q v (S ∩ (P : Set (V K)))) (by omega)
    have fp : f ∉ P := fun e => out (in_values ⟨hf,e⟩)
    let R := P ⊔ Submodule.span K {f}
    have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
      (Submodule.subset_span (Set.mem_singleton f))
    have dr : finrank K R = n+1+1 := (Submodule.finrank_sup_span_singleton fp).trans
      (congrArg (· + 1) dp)
    refine ⟨R,dr,⟨f,hf,fr⟩,?_⟩
    apply (Submodule.finrank_mono (A.spread op ne cap five live hf out)).trans
    have hi := Submodule.finrank_sup_add_finrank_inf_eq
      (valueSpan Q v (S ∩ (P : Set (V K)))) (values Q v f)
    obtain ⟨g,hg,gp⟩ := live
    let U := valueSpan Q v (S ∩ (P : Set (V K)))
    have sub : values Q v g ≤ U := in_values ⟨hg,gp⟩
    have go : ¬values Q v f ≤ values Q v g := fun e => out (e.trans sub)
    have dp' : finrank K (Submodule.span K {g} ⊔ Submodule.span K {f} : Submodule K (V K)) ≤ 2 := by
      rw [Submodule.finrank_sup_span_singleton (outside go),
        finrank_span_singleton (show g ≠ 0 from fun e => A.good g hg (by rw [e,zero_dotProduct]))]
    let T := Submodule.span K {g} ⊔ Submodule.span K {f}
    have su : values Q v g ⊔ values Q v f ≤ valueSpan Q v (S ∩ (T : Set (V K))) := by
      refine sup_le (in_values ⟨hg,?_⟩) (in_values ⟨hf,?_⟩)
      · exact (le_sup_left : Submodule.span K {g} ≤ T) (Submodule.subset_span (Set.mem_singleton g))
      exact (le_sup_right : Submodule.span K {f} ≤ T) (Submodule.subset_span (Set.mem_singleton f))
    have hi' := (Submodule.finrank_mono su).trans (A.line_bound op ne cap five dp')
    have h := Submodule.finrank_sup_add_finrank_inf_eq (values Q v g) (values Q v f)
    have strict := Submodule.finrank_mono (inf_le_inf_right (values Q v f) sub)
    have val := A.values_dim g hg
    have core := A.core
    unfold U at strict
    omega


omit five in
theorem six_values : finrank K (valueSpan Q v S) ≤ 6 := by
  by_contra! large
  obtain ⟨P,dp,_,_⟩ := A.climb op ne cap (by omega) 4 large
  have hi := P.finrank_le
  rw [show finrank K (V K) = 4 by simp [V],dp] at hi
  omega

end NullBand
end
end High39

/-! When the projected second conductor has dimension three and the full one vanishes, the defects have at most six dimensions in total. -/
namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


structure Drift (a : Square K I) (η : V K) (S : Set (V K)) (v : V K) : Prop where
  window : Window a η S 3
  core : finrank K (fullZ a η) = 0
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0

namespace Drift
variable (A : Drift a η S v)
include A
theorem band : NullBand (globalDefect a η) v S := by
  refine ⟨fun f hf g _ => A.window.line f hf g,A.good,?_,?_⟩
  · intro f hf
    rw [global_fibre,A.window.dim _ hf]
  rw [global_ker A.window.prep.hη]
  exact A.core

theorem prod_le : Rank344.M a η * pool a η S ≤ lifted a η S v := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨B,hB,rfl⟩ y hy
  obtain ⟨w,hw⟩ := hyperplaneInput_surjective η A.window.prep.hη ⟨B,hB⟩
  rw [← show (hyperplaneInput η w).val = B from congrArg Subtype.val hw]
  change globalDefect a η y w ∈ defects a η S v
  have work : pool a η S ≤ (defects a η S v).comap ((globalDefect a η).flip w) := by
    apply iSup_le
    intro g z hz
    change globalDefect a η z w ∈ defects a η S v
    rw [fibre_value (globalDefect a η) g.val z hz v (A.good _ g.property) w]
    exact Submodule.smul_mem _ _ ⟨z,fibre_in _ _ g.property hz,rfl⟩
  exact work hy

theorem upper : finrank K (lifted a η S v) ≤ 12 + finrank K (defects a η S v) :=
  extend_upper A.window.prep.hη _

theorem pool_le : pool a η S ≤ lifted a η S v :=
  (le_mul_of_one_mem _ _ A.window.prep.h1).trans A.prod_le

theorem pool_cap : finrank K (pool a η S) ≤ 12 + finrank K (defects a η S v) :=
  (Submodule.finrank_mono A.pool_le).trans A.upper


variable [Infinite K]

theorem six : finrank K (defects a η S v) ≤ 6 :=
  A.band.six_values A.window.line A.window.live A.pool_cap

theorem near (b : ℕ) (bb : 4 ≤ b) (bt : b ≤ 5)
    (hb : b ≤ finrank K (defects a η S v)) :
    finrank K (lifted a η S v) + b ≤ finrank K (inner a η S v) + 5 := by
  have low := A.band.lower A.window.line A.window.live b bb bt hb
  have sub : pool a η S ≤ inner a η S v := fun _ hx => mem_conductor.mpr
    (fun _ hm => A.prod_le (Submodule.mul_mem_mul hm hx))
  have big : 7 + b + finrank K (defects a η S v) ≤ finrank K (inner a η S v) :=
    low.trans (Submodule.finrank_mono sub)
  have upper := A.upper
  omega

open High39.Last.Setting

theorem answer_bound (hf : f ∈ S) (zero : f ⬝ᵥ r = 0) :
    finrank K ((answer a η r).domRestrict (lifted a η S v)).range ≤ 3 := by
  let L := lifted a η S v
  let T := (answer a η r).domRestrict L
  let H := T.ker.map L.subtype
  have base : B0 a η ≤ H := by
    intro x hx
    exact ⟨⟨x,base_in hx⟩,quiet_iff.mp (base_quiet A.window.prep hx) r,rfl⟩
  have sub : values (globalDefect a η) v f ≤ H.map (B0 a η).mkQ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨⟨_,lift_in hf hz⟩,kill A.window.prep hz v r zero,rfl⟩,rfl⟩
  have low := Submodule.finrank_mono sub
  have dim := count_kernel (B0 a η).mkQ H
  rw [Submodule.ker_mkQ,inf_eq_right.mpr base,b_dim _ _ A.window.prep.hη] at dim
  have ker : finrank K H = finrank K T.ker := Submodule.finrank_map_subtype_eq _ _
  have pos := A.band.values_dim f hf
  have core := A.band.core
  rw [ker] at dim
  have eq := T.finrank_range_add_finrank_ker
  rw [← dim] at eq
  have cap : finrank K L ≤ 12 + finrank K (defects a η S v) := A.upper
  have d := A.six
  change finrank K T.range ≤ 3
  have g : 3 ≤ finrank K (H.map (B0 a η).mkQ) :=
    (show 3 ≤ finrank K (values (globalDefect a η) v f) from by omega).trans low
  have high : finrank K T.range + (3 + 12) ≤ 12 + 6 :=
    (Nat.add_le_add_left (Nat.add_le_add_right g 12) _).trans
      (eq.le.trans (cap.trans (Nat.add_le_add_left d 12)))
  exact Nat.le_of_add_le_add_right high

theorem obstruction (hf : f ∈ S) (zero : f ⬝ᵥ r = 0) (rn : r ≠ 0)
    (cover : ∀ B : M4 K, ∃ x ∈ lifted a η S v, answer a η r x = answer a η r (a.toCoefficients.beta B)) :
    False := by
  let D : V K →ₗ[K] M4 K := (vecMulVecBilin K K).flip r
  have inj : Function.Injective D := (injective_iff_map_eq_zero D).mpr
    (fun x h => ((outerProduct_eq_zero_iff x r).mp h).resolve_right rn)
  have sub : D.range ≤ ((answer a η r).domRestrict (lifted a η S v)).range := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ A.window.prep.hη
    obtain ⟨x,hx,e⟩ := cover (vecMulVec y g)
    refine ⟨⟨x,hx⟩,?_⟩
    change answer a η r x = vecMulVec y r
    rw [e]
    change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) *
      a.toCoefficients.beta (vecMulVec y g)) = vecMulVec y r
    rw [gammaOut_mul,mul_vecMulVec,vecMulVec_mulVec,hg,op_smul_eq_smul,one_smul]
  have bad := (Submodule.finrank_mono sub).trans (A.answer_bound hf zero)
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at bad
  contradiction



theorem not_full (rect : RectBound K 3 33) (hr : Fintype.card I = 39) (tr : Triples a η)
    (big : 4 ≤ finrank K (defects a η S v))
    (full : sat a η S v = lifted a η S v) : False := by
  classical
  let N := lifted a η S v
  have close : finrank K N ≤ finrank K (inner a η S v) + 1 := by
    have := A.near 4 le_rfl (by decide) big
    unfold N
    omega
  obtain ⟨f,hf⟩ := A.window.live
  obtain ⟨r,rn,zero,parts⟩ := exception (N:=N) A.window.prep hr (A.window.center f hf).1
    ((Submodule.finrank_mono (show sat a η S v ≤ N from sat_le)).trans close)
  have eq : Rank344.M a η * conductor N (Rank344.M a η) = N := full
  rw [eq] at parts
  apply A.obstruction hf zero rn
  intro B
  let y := a.toCoefficients.beta B
  let C := Set.range (coordinateComponent N)
  let _ : Fintype C := Fintype.ofFinite C
  have sum : (∑ c : C, coordinateProjection K c.val y) = y :=
    sum_coordinateProjection_eq (fun c : C => c.val) (coordinateBlocks_pairwise_disjoint N)
      (fun i => ⟨⟨_,i,rfl⟩,mem_coordinateComponent_self N i⟩) y
  change answer a η r y ∈ N.map (answer a η r)
  rw [← sum,map_sum]
  apply Submodule.sum_mem
  rintro ⟨_,i,rfl⟩ _
  let G := coordinateComponent N i
  rcases parts i with same|dead
  · have cap : G.ncard ≤ 3 := by
      rcases Four.split same rect A.window.prep hr i (mem_coordinateComponent_self N i) with eq|small
      · exact proportional_three a rect A.window.prep.hn hr G (a.U i)
          (fun j hj => ⟨1,by rw [one_smul,eq j hj]⟩)
      exact small.trans (by decide)
    obtain ⟨x,hx,e⟩ := project_beta tr (show B0 a η ≤ N from base_in) G (Or.inr cap) B
    exact ⟨_,coordinateComponent_stable N i _ hx,congrArg (answer a η r) e⟩
  have z : words a η r * coordinateProjection K G y = 0 := by
    funext j
    by_cases hj : j ∈ G
    · simp [dead j hj]
    simp [hj]
  change gammaOut a (words a η r * coordinateProjection K G y) ∈ _
  rw [z,map_zero]
  exact Submodule.zero_mem _


theorem fixed (rect : RectBound K 3 33) (hr : Fintype.card I = 39) (tr : Triples a η) :
    finrank K (defects a η S v) = 3 := by
  obtain ⟨f,hf⟩ := A.window.live
  have lo := A.band.values_dim f hf
  have le : finrank K (values (globalDefect a η) v f) ≤ finrank K (defects a η S v) :=
    Submodule.finrank_mono (in_values hf)
  have core := A.band.core
  by_contra ne
  have big : 4 ≤ finrank K (defects a η S v) := by omega
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sat_le (A.not_full rect hr tr big))
  have inc : inner a η S v ≤ sat a η S v := le_mul_of_one_mem _ _ A.window.prep.h1
  have low := (Submodule.finrank_mono inc).trans_lt lt
  have four : finrank K (defects a η S v) ≤ 4 := by
    by_contra! h
    have := A.near 5 (by decide) le_rfl h
    omega
  have hi := A.near 4 le_rfl (by decide) big
  have near : finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 1 := by omega
  exact Four.proper_count rect A.window.prep hr tr base_in near
    (A.upper.trans (Nat.add_le_add_left (four.trans (by decide : 4 ≤ 5)) 12))
    (lt_of_le_of_ne sat_le (A.not_full rect hr tr big))

theorem all_lifts (d : finrank K (defects a η S v) = 3)
    (x : V K) (y : QuotB a η) (hy : y ∈ defects a η S v) :
    tensor x y ∈ (globalDefect a η).range := by
  let P := (globalDefect a η).range.comap (tensor.flip y)
  have cover (f : V K) (hf : f ∈ S) : f ∈ P := by
    have dim := A.band.values_dim f hf
    have core := A.band.core
    have eq := Submodule.eq_of_le_of_finrank_le
      (show values (globalDefect a η) v f ≤ defects a η S v from in_values hf) (by omega)
    obtain ⟨z,hz,h⟩ := eq.ge hy
    change tensor f y ∈ (globalDefect a η).range
    rw [← h]
    refine ⟨(f ⬝ᵥ v) • z,?_⟩
    apply LinearMap.ext
    intro u
    change globalDefect a η ((f ⬝ᵥ v) • z) u = (f ⬝ᵥ u) • globalDefect a η z v
    rw [map_smul,LinearMap.smul_apply,fibre_value _ f z hz v (A.good f hf) u,
      smul_smul,mul_div_cancel₀ _ (A.good f hf)]
  have full : P = ⊤ := by
    by_contra ne
    obtain ⟨f,hf,out⟩ := A.window.line.avoid A.window.live (fun _ : Unit => P) (fun _ => ne)
    exact out () (cover f hf)
  exact full.ge (show x ∈ (⊤ : Submodule K (V K)) from trivial)

end Drift

end
end Length39.Null

namespace Length39.Null
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


namespace Drift
variable [Infinite K] (A : Drift a η S v)
include A
open High39.Last.Setting
theorem control_out (P : Submodule K (V K)) (dp : finrank K P ≤ 3)
    (D : Submodule K (I → K)) (base : B0 a η ≤ D)
    (all : ∀ f ∈ S, f ∉ P → ∀ z ∈ fibre (globalDefect a η) f, words a η v * z ∈ D) :
    lifted a η S v ≤ D := by
  obtain ⟨g,hg,out⟩ := Band.escape A.window.line A.window.live dp
  apply control D base
  intro f hf
  by_cases fp : f ∈ P
  · change fibre (globalDefect a η) f ≤ D.comap (LinearMap.mulLeft K (words a η v))
    apply A.band.specialize_many f hf g hg {0} (Set.finite_singleton _)
    intro t tn h
    have off : f+t • g ∉ P := fun e => out ((Submodule.smul_mem_iff P
      (show t ≠ 0 from tn)).mp ((Submodule.add_mem_iff_right P fp).mp e))
    exact all _ h off
  exact all _ hf fp



variable (speaks : ¬ lifted a η S v ≤ quiet a η)
include speaks

theorem axis_step (P : Submodule K (V K)) (dp : finrank K P ≤ 3) :
    ∃ R : Submodule K (V K), finrank K R = finrank K P + 1 ∧
      along a η S v P < along a η S v R := by
  by_contra no
  apply speaks
  apply A.control_out P dp (quiet a η) (base_quiet A.window.prep)
  intro f hf out z hz
  let R := P ⊔ Submodule.span K {f}
  have sub : P ≤ R := le_sup_left
  have incl : along a η S v P ≤ along a η S v R := fun x hx =>
    ⟨hx.1,fun u hu => hx.2 u (fun g hg => hu _ (sub hg))⟩
  have back : along a η S v R ≤ along a η S v P :=
    by_contra (fun e => no ⟨R,Submodule.finrank_sup_span_singleton out,lt_of_le_not_ge incl e⟩)
  apply off_axis A.window.prep out hz (S:=S)
  have fr : f ∈ R := (le_sup_right : Submodule.span K {f} ≤ R)
    (Submodule.subset_span (Set.mem_singleton f))
  exact back ⟨lift_in hf hz,fun u hu => kill A.window.prep hz v u (hu _ fr)⟩

theorem four : 4 ≤ finrank K (defects a η S v) := by
  obtain ⟨P,dp,rise⟩ := A.axis_step speaks ⊥ (by rw [finrank_bot];decide)
  rw [finrank_bot,zero_add] at dp
  obtain ⟨U,du,pu⟩ := A.axis_step speaks P (by omega)
  obtain ⟨R,dr,ur⟩ := A.axis_step speaks U (by omega)
  obtain ⟨T,dt,rt⟩ := A.axis_step speaks R (by omega)
  have l₀ := Submodule.finrank_lt_finrank_of_lt rise
  have l₁ := Submodule.finrank_lt_finrank_of_lt pu
  have l₂ := Submodule.finrank_lt_finrank_of_lt ur
  have l₃ := Submodule.finrank_lt_finrank_of_lt rt
  have sub : along a η S v T ≤ lifted a η S v := fun _ hx => hx.1
  have hi := (Submodule.finrank_mono sub).trans A.upper
  have lo := Submodule.finrank_mono (along_base (S:=S) (v:=v) A.window.prep ⊥)
  rw [b_dim _ _ A.window.prep.hη] at lo
  omega

end Drift

theorem fixed_plane [Infinite K] (rect : RectBound K 3 33) (A : Data a η S 3)
    (core : finrank K (fullZ a η) = 0) :
    ∃ W : Submodule K (QuotB a η), finrank K W = 3 ∧
      (∀ x y, y ∈ W → tensor x y ∈ (globalDefect a η).range) ∧
      extensionBy a η W ≤ quiet a η ∧
      12 ≤ finrank K (conductor (extensionBy a η W) (Rank344.M a η)) := by
  obtain ⟨f,hf⟩ := A.win.live
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (A.win.center f hf).1
  let T := S ∩ {x | x ∉ coordinateHyperplane v}
  have ht : f ∈ T := ⟨hf,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
  have D : Drift a η T v := ⟨⟨A.win.prep,A.win.line.inter (outside_open _),⟨f,ht⟩,
    fun g hg => A.win.center _ hg.1,fun g hg => A.win.dim _ hg.1⟩,core,
    fun x h e => h.2 ((dotProduct_comm v x).trans e)⟩
  have d := D.fixed rect A.size A.triples
  refine ⟨_,d,D.all_lifts d,by_contra (fun h => by have := D.four h; omega),?_⟩
  have low := lifted_rank (globalDefect a η) _ (D.all_lifts d) _ (extension_iff A.win.prep _)
  rw [global_ker A.win.prep.hη,core,d] at low
  exact low


theorem quiet_cap [IsAlgClosed K] [CharZero K] (A : Data a η S 3)
    (rect : RectBound K 3 33) (gen : Polar.Generic a η) (dense : Three.DenseGood a η S 3) :
    finrank K (quiet a η) ≤ 15 := by
  obtain ⟨_,_,c,_,_,G⟩ := Small.choose_refined A dense
  have low := Three.small_dual rect G.rd A.size (Small.no_five rect A gen (by decide) G)
  rw [same_dual] at low
  apply le_trans _ low
  apply Submodule.finrank_mono
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro r
  change rowLinearEquiv (answer a η r x) = 0
  rw [quiet_iff.mp hx r,map_zero]

end
end Length39.Null
