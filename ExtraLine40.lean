module

public import JumpFour39

@[expose] public section

/-! A variant of the flag bounds with one additional dimension
in the generated space. First isolate the projective case,
using the same interpolation as FlagProjective and FlagValues. -/
namespace Length39.ExtraBand
open Module MMRank Matrix Projection44 Moving39 High39 High39.Band
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable {Q : X →ₗ[K] V K →ₗ[K] Y} {v : V K} {S T : Set (V K)}

variable [Infinite K] (A : Band Q v S)
include A

variable (op : OpenLine K S) (ne : S.Nonempty)
    (cap : finrank K (generated Q S) ≤ 13 + finrank K (valueSpan Q v S))
    (large : 5 ≤ finrank K (valueSpan Q v S))

section
variable (lowLine : ∀ P : Submodule K (V K), finrank K P ≤ 2 →
    finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ 2)
include lowLine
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
  have high : finrank K U ≤ 2 := lowLine P dp
  have low := Submodule.finrank_lt_finrank_of_lt big
  rw [A.values_dim f hf] at low
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  exact (in_values (show h ∈ S ∩ (P : Set (V K)) from ⟨hh,join⟩)).trans eq.ge

include op in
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
  have proj := projective A lowLine hu hf (fun e => out (e.trans us)) hgood inside
  exact Submodule.map_le_iff_le_comap.mp (proj.trans (sup_le (us.trans le_sup_left) le_sup_right))

include op ne in
theorem climb (n : ℕ) (hn : n+1 ≤ finrank K (valueSpan Q v S)) :
    ∃ P : Submodule K (V K), finrank K P = n+1 ∧ (S ∩ (P : Set (V K))).Nonempty ∧
      finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ n+1 := by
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
    exact (Submodule.finrank_mono sub).trans_eq (A.values_dim f hf)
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
    apply (Submodule.finrank_mono (spread A op lowLine live hf out)).trans
    have hi := Submodule.finrank_sup_add_finrank_inf_eq
      (valueSpan Q v (S ∩ (P : Set (V K)))) (values Q v f)
    rw [A.values_dim f hf] at hi
    omega


end

include op ne cap large

theorem three_line (P : Submodule K (V K)) (dp : finrank K P ≤ 2) :
    finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) ≤ 3 := by
  by_contra! big
  have lo := A.start P (by omega)
  obtain ⟨U,du,_,su⟩ := A.step op ne (show finrank K P ≤ 3 by omega) 5 large (by omega)
  obtain ⟨g,hg,gu⟩ := escape op ne (show finrank K U ≤ 3 by omega)
  have := A.grow U g hg gu
  omega

theorem high_line :
    ∃ P : Submodule K (V K), finrank K P ≤ 2 ∧
      finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) = 3 := by
  by_contra! no
  have low P dp := Nat.le_of_lt_succ (lt_of_le_of_ne (three_line A op ne cap large P dp) (no P dp))
  obtain ⟨P,dp,_,_⟩ := climb A op ne low 4 large
  have hi := P.finrank_le
  rw [show finrank K (V K) = 4 by simp [V],dp] at hi
  omega

theorem through_line (P : Submodule K (V K)) (dp : finrank K P ≤ 2)
    (high : finrank K (valueSpan Q v (S ∩ (P : Set (V K)))) = 3) {f : V K}
    (hf : f ∈ S) (out : ¬values Q v f ≤ valueSpan Q v (S ∩ (P : Set (V K)))) :
    valueSpan Q v (S ∩ ((P ⊔ Submodule.span K {f} : Submodule K (V K)) : Set (V K))) ≤
      valueSpan Q v (S ∩ (P : Set (V K))) ⊔ values Q v f := by
  let R := P ⊔ Submodule.span K {f}
  let W := valueSpan Q v (S ∩ (P : Set (V K)))
  let Z := valueSpan Q v (S ∩ (R : Set (V K)))
  have fp : f ∉ P := fun e => out (in_values ⟨hf,e⟩)
  have fr : f ∈ R := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have sub : P ≤ R := le_sup_left
  have inc : W ⊔ values Q v f ≤ Z := sup_le
    (values_mono (fun _ h => ⟨h.1,sub h.2⟩)) (in_values ⟨hf,fr⟩)
  have strict : W < W ⊔ values Q v f :=
    lt_of_le_not_ge le_sup_left (fun back => out (le_sup_right.trans back))
  have low := Submodule.finrank_lt_finrank_of_lt strict
  have dr : finrank K R ≤ 3 := by
    unfold R
    rw [Submodule.finrank_sup_span_singleton fp]
    omega
  obtain ⟨g,hg,go⟩ := escape op ne dr
  have h := A.grow R g hg go
  have k := A.start P (by omega)
  have m := A.grow_to sub f hf fr fp
  apply (Submodule.eq_of_le_of_finrank_le inc ?_).ge
  unfold W at low ⊢
  unfold Z
  omega

end
end Length39.ExtraBand
