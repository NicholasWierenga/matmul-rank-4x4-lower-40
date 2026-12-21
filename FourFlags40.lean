module

public import JumpFour39
public import SharpLines40

@[expose] public section

/-! Rank growth along flags of centers, via the fibers of the defect
operator in the case of four projected and at most two full dimensions. -/
namespace High39
open Module MMRank Matrix Projection44 Moving39
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K) (S : Set (V K))


structure FourBand : Prop where
  open' : ∀ f ∈ S, ∀ g ∈ S, Set.Finite {t : K | f+t • g ∉ S}
  good : ∀ f ∈ S, f ⬝ᵥ v ≠ 0
  dim : ∀ f ∈ S, finrank K (fibre Q f) = 4
  core : finrank K Q.ker ≤ 2

variable {Q v S}
namespace FourBand
variable (A : FourBand Q v S)
include A

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem cut (P : Submodule K (V K)) : FourBand Q v (S ∩ (P : Set (V K))) := by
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
  let M := {x : V K | finrank K (T x).ker ≤ 3}
  have op : OpenLine K M := kernel_open T 3
  obtain ⟨c,hc⟩ := (fin.union ((A.open' f hf g hg).union (op f (show finrank K (T f).ker ≤ 3 by unfold T;omega) g))).exists_notMem
  have cn : c ∉ bad := fun h => hc (Or.inl h)
  have good : f+c • g ∈ S := by_contra (fun h => hc (Or.inr (Or.inl h)))
  have inM : f+c • g ∈ M := by_contra (fun h => hc (Or.inr (Or.inr h)))
  have hi := restricted_ker Q v L _ (A.good _ good)
  rw [inf_eq_left.mpr (sub c cn good)] at hi
  have dim := A.dim _ good
  rw [← hi,Submodule.finrank_map_subtype_eq] at dim
  have z : 4 ≤ 3 := dim.ge.trans inM
  omega

omit [FiniteDimensional K Y] in
theorem values_dim (f : V K) (hf : f ∈ S) : finrank K (values Q v f) + finrank K Q.ker = 4 := by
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


theorem lower (op : OpenLine K S) (ne : S.Nonempty) (b : ℕ) (bb : 3 ≤ b) (bt : b ≤ 4)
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
  obtain ⟨R,dr,vr,sr⟩ := A.step op sn (show finrank K P ≤ 3 by omega) 3 (bb.trans hb) (by omega)
  have hr := Submodule.finrank_mono (fibre_in Q f
    (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.subset_span (Set.mem_singleton _)⟩))
  rw [A.dim f hf] at hr
  obtain ⟨U,du,_,su⟩ := A.step op sn (show finrank K R ≤ 3 by omega) b hb (by omega)
  obtain ⟨g,hg,gu⟩ := escape op sn (show finrank K U ≤ 3 by omega)
  have := A.grow U g hg gu
  omega

theorem full_core (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (five : 5 ≤ finrank K (valueSpan Q v S)) : finrank K Q.ker = 2 := by
  by_contra h
  obtain ⟨f,hf⟩ := ne
  have sn : S.Nonempty := ⟨f,hf⟩
  let P := Submodule.span K {f}
  have dp : finrank K P = 1 :=
    finrank_span_singleton (show f ≠ 0 from fun h => A.good f hf (by rw [h,zero_dotProduct]))
  have low := Submodule.finrank_mono (in_values (Q:=Q) (v:=v)
    (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.subset_span (Set.mem_singleton _)⟩))
  have valdim := A.values_dim f hf
  have core := A.core
  obtain ⟨R,dr,vr,sr⟩ := A.step op sn (show finrank K P ≤ 3 by omega) 4 (by omega) (by omega)
  have hr := Submodule.finrank_mono (fibre_in Q f
    (show f ∈ S ∩ (P : Set (V K)) from ⟨hf,Submodule.subset_span (Set.mem_singleton _)⟩))
  rw [A.dim f hf] at hr
  obtain ⟨U,du,_,su⟩ := A.step op sn (show finrank K R ≤ 3 by omega) 5 five (by omega)
  obtain ⟨g,hg,gu⟩ := escape op sn (show finrank K U ≤ 3 by omega)
  have := A.grow U g hg gu
  omega

theorem line_bound (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 12 + finrank K (valueSpan Q v S))
    (five : 5 ≤ finrank K (valueSpan Q v S)) (dp : finrank K P ≤ 2) :
    finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ 3 := by
  by_contra! large
  obtain ⟨f,hf,_⟩ := strict_value (Q:=Q) (v:=v) (S:=S ∩ (P : Set (V K))) ⊥
    (by rw [finrank_bot]; omega)
  obtain ⟨g,hg,ne'⟩ := strict_value (Q:=Q) (v:=v) (S:=S ∩ (P : Set (V K))) (values Q v f)
    (by have := A.values_dim f hf.1;have := A.full_core op ne cap five; omega)
  have lo := (A.cut P).grow (Submodule.span K {f}) g hg (outside ne')
  have sub := Submodule.finrank_mono (fibre_in Q f
    (show f ∈ S ∩ (P : Set (V K)) ∩ (Submodule.span K {f} : Set (V K)) from
      ⟨hf,Submodule.subset_span (Set.mem_singleton f)⟩))
  rw [A.dim f hf.1] at sub
  obtain ⟨U,du,_,su⟩ := A.step op ne (show finrank K P ≤ 3 by omega) 5 five (by omega)
  obtain ⟨h,hh,hu⟩ := escape op ne (show finrank K U ≤ 3 by omega)
  have := A.grow U h hh hu
  omega

end FourBand
end
end High39
