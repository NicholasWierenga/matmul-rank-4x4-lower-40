module

public import AfterEqual

@[expose] public section

/-! The full response span has dimension at most five. The
diagonal test space can overlap the full readings in at most one
dimension, since two independent overlaps would give eight
independent response values. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev combined (a : Square K I) (η : V K) :=
  (probes a η).range ⊔ (diagonal K).range

theorem combined_sub (hη : η ≠ 0) : combined a η ≤ (dualTest a η).range := by
  apply sup_le probes_sub
  rintro _ ⟨s,rfl⟩
  exact diagonal_mem hη _

theorem overlap_line (low : finrank K (planeValues a η) ≤ 6)
    (s : V K) (sn : s ≠ 0) (hs : diagonal K s ∈ (probes a η).range)
    (t : V K) (ht : diagonal K t ∈ (probes a η).range) :
    t ∈ Submodule.span K {s} := by
  by_contra out
  obtain ⟨x,xs,xt⟩ := unit_separate s t
    (by
      intro mem
      have tn : t ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
      have he := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
        (by rw [finrank_span_singleton sn,finrank_span_singleton tn])
      exact out (he.ge (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨y,yt,ys⟩ := unit_separate t s out
  obtain ⟨R,hR⟩ := hs
  obtain ⟨S,hS⟩ := ht
  have one (v w : V K) : R (normalizedRead a η v w) = (w ⬝ᵥ s) • v := by
    rw [dotProduct_comm]
    exact DFunLike.congr_fun (DFunLike.congr_fun hR v) w
  have two (v w : V K) : S (normalizedRead a η v w) = (w ⬝ᵥ t) • v := by
    rw [dotProduct_comm]
    exact DFunLike.congr_fun (DFunLike.congr_fun hS v) w
  have sur : Function.Surjective (R.prod S) := by
    rintro ⟨v,w⟩
    refine ⟨normalizedRead a η v x + normalizedRead a η w y,?_⟩
    apply Prod.ext
    · change R (_ + _) = v
      rw [map_add,one,one,xs,ys,one_smul,zero_smul,add_zero]
    change S (_ + _) = w
    rw [map_add,two,two,xt,yt,one_smul,zero_smul,zero_add]
  have big := (R.prod S).finrank_range_le
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,
      show finrank K (V K) = 4 by simp [V]] at big
  omega

theorem at_most_five (hη : η ≠ 0) (hr : Fintype.card I = 38) :
    finrank K (planeValues a η) ≤ 5 := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  let Q := (probes a η).range
  let L := (diagonal K).range
  have cap := (Submodule.finrank_mono (combined_sub (a:=a) hη)).trans (dual_upper hη hr)
  change finrank K ↥(Q ⊔ L : Submodule K (Double K)) ≤ 26 at cap
  have dq : finrank K Q = 4 * finrank K (planeValues a η) := probe_size
  have dl : finrank K L = 4 := by
    unfold L
    rw [LinearMap.finrank_range_of_inj diagonal_inj];simp [V]
  have le := Submodule.finrank_mono (show Q ≤ Q ⊔ L from le_sup_left)
  have low : finrank K (planeValues a η) ≤ 6 := by omega
  have small : finrank K ↥(Q ⊓ L : Submodule K (Double K)) ≤ 1 := by
    by_cases bot : Q ⊓ L = ⊥
    · rw [bot,finrank_bot];decide
    obtain ⟨_,⟨hs,⟨s,rfl⟩⟩,hn⟩ := (Submodule.ne_bot_iff _).mp bot
    have sn : s ≠ 0 := fun e => hn (by rw [e,map_zero])
    have sub : Q ⊓ L ≤ Submodule.span K {diagonal K s} := by
      rintro _ ⟨ht,⟨t,rfl⟩⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (overlap_line low s sn hs t ht)
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩
    have mono := Submodule.finrank_mono sub
    rw [finrank_span_singleton (show diagonal K s ≠ 0 from hn)] at mono
    exact mono
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K) Q L
  omega

end
end High39
