module

public import MissingPair40

@[expose] public section

/-! All directions admitting the two-column product lie on
finitely many projective points. Hence some plane avoids all of
them and may also avoid any specified extra line. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

variable {H : Submodule K (V K)}

omit [Fintype I] in
theorem Plane.same (P : Plane η H) (hn : η ≠ 0)
    {φ : V K} (ht : θ ∈ H) (tn : θ ≠ 0) (he : φ ∈ H)
    (e : φ ∈ coordinateOrthogonal (pairRows η θ)) :
    φ ∈ Submodule.span K {θ} := by
  let U := coordinateOrthogonal (pairRows η θ)
  have strict : U ⊓ H < U := by
    apply lt_of_le_not_ge inf_le_left
    intro inc
    have inside : η ∈ H := (inc (first_orth η θ)).2
    exact P.free η inside hn (Submodule.subset_span (Set.mem_singleton _))
  have d := Submodule.finrank_lt_finrank_of_lt strict
  rw [show finrank K U = 2 from orth_size hn (P.free θ ht tn)] at d
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (show θ ∈ U ⊓ H from ⟨second_orth _ _,ht⟩))
    ((Nat.le_of_lt_succ d).trans_eq (finrank_span_singleton tn).symm)
  exact eq.ge ⟨e,he⟩

omit [Fintype I] in
theorem avoid_lines [Infinite K] (P : Plane η H) {J : Type*} [Finite J] (D : J → Set (V K))
    (unique : ∀ j, ∀ u ∈ D j, u ≠ 0 → ∀ v ∈ D j, v ∈ Submodule.span K {u}) :
    ∃ U : Submodule K (V K), U ≤ H ∧ 2 ≤ finrank K U ∧
      ∀ v ∈ U, v ≠ 0 → ∀ j, v ∉ D j := by
  have ex (j : J) : ∃ L : Submodule K (V K), L ≠ ⊤ ∧
      ∀ v ∈ D j, v ≠ 0 → ∀ b, b ⬝ᵥ v = 0 → b ∈ L := by
    by_cases h : ∃ u ∈ D j, u ≠ 0
    · obtain ⟨u,hu,un⟩ := h
      refine ⟨coordinateHyperplane u,?_,?_⟩
      · intro e
        have z := hyper_dim _ un
        rw [e,finrank_top,show finrank K (V K) = 4 by simp [V]] at z
        contradiction
      intro v hv vn b hb
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (unique j v hv vn u hu)
      change b ⬝ᵥ v = 0 at hb
      change (c • v) ⬝ᵥ b = 0
      rw [smul_dotProduct,dotProduct_comm,hb,smul_zero]
    exact ⟨⊥,bot_ne_top,fun v hv vn => False.elim (h ⟨v,hv,vn⟩)⟩
  choose L prop hits using ex
  obtain ⟨b,hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L prop
  let f := dotProductBilin K K b
  have dim := count_kernel f H
  rw [P.dim] at dim
  have high := (H.map f).finrank_le
  rw [finrank_self] at high
  refine ⟨H ⊓ f.ker,inf_le_left,?_,fun v hv vn j hj => hb j (hits j v hj vn b hv.2)⟩
  exact (show ∀ m n : ℕ, m+n = 3 → m ≤ 1 → 2 ≤ n by omega) _ _ dim high

variable [IsAlgClosed K] (A : Scene a η)
  (small : finrank K (dualTest a η).ker ≤ 15) (P : Plane η H)
include A small P

theorem plane_free (F : Submodule K (V K)) (df : finrank K F ≤ 1) :
    ∃ U : Submodule K (V K), U ≤ H ∧ 2 ≤ finrank K U ∧
      ∀ θ ∈ U, θ ≠ 0 → θ ∉ F ∧ ∀ y, ¬ Incidence a η θ y := by
  classical
  obtain ⟨E⟩ := model a A.prep.hη
  let X := {p : Point a η // p.θ ∈ H}
  let W := Set.range (fun p : X => p.val.ratio E • p.val.y)
  have fw : W.Finite := finite_words A E (fun p : X => p.val) P (fun p => p.property)
  let _ : Finite W := fw.to_subtype
  let D : Option ((Set I) ⊕ ↥W) → Set (V K)
    | none => F
    | some (.inl G) => {v | v ∈ H ∧ ∃ y, Incidence a η v y ∧ G.Nonempty ∧ {i | y i = 0} = G}
    | some (.inr z) => {v | v ∈ H ∧ Incidence a η v z.val}
  have unique (j) (u : V K) (hu : u ∈ D j) (un : u ≠ 0) (v : V K) (hv : v ∈ D j) :
      v ∈ Submodule.span K {u} := by
    rcases j with _|⟨G|z⟩
    · have eq : Submodule.span K {u} = F := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) (df.trans_eq (finrank_span_singleton un).symm)
      exact eq.ge hv
    · obtain ⟨hU,y,hy,⟨i,hi⟩,ey⟩ := hu
      obtain ⟨hV,w,hw,_,ew⟩ := hv
      exact P.same A.prep.hη hU un hV
        (A.same_missing small hy hw i (ey.ge hi) (ey.trans ew.symm))
    obtain ⟨hU,hy⟩ := hu
    obtain ⟨hV,hw⟩ := hv
    apply P.same A.prep.hη hU un hV
    have eq : pairRows η u = pairRows η v :=
      (hy.row_eq A small).symm.trans (hw.row_eq A small)
    rw [eq]
    exact second_orth _ _
  obtain ⟨U,sub,dim,out⟩ := avoid_lines P D unique
  refine ⟨U,sub,dim,fun θ hθ tn => ⟨out _ hθ tn none,?_⟩⟩
  intro y Q
  by_cases all : ∀ i, y i ≠ 0
  · obtain ⟨p,ht,he⟩ := Q.point all
    let c := p.ratio E
    have cn : c ≠ 0 := p.ratio_ne E A.prep.hη
    have mem : c • y ∈ W := ⟨⟨p,by rw [ht];exact sub hθ⟩,by change c • p.y = _;rw [he]⟩
    apply out _ hθ tn (some (.inr ⟨_,mem⟩))
    refine ⟨sub hθ,Q.out,smul_ne_zero cn Q.active,Submodule.smul_mem _ _ Q.base,?_⟩
    intro x
    change pairSource a η θ x * (c • y) ∈ pairTarget a η θ
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (Q.hit x)
  push Not at all
  exact out _ hθ tn (some (.inl {i | y i = 0})) ⟨sub hθ,y,Q,all,rfl⟩


end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.plane_free
