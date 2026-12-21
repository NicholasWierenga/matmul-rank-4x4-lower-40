module

public import NoFixedPlane40

@[expose] public section

/-! A plane shared by two independent maps on a typical chart forces
a common zero of the projected symmetric families. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Four.Chart Length39.Three
noncomputable section
variable {K : Type*} [Field K]
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

private theorem invisible (P : Physical T)
    (J : P3 K →ₗ[K] V K) (inj : Function.Injective J)
    (X : Submodule K H) (dx : finrank K X = 2)
    (L : Submodule K (V K)) (dl : finrank K L = 2)
    (onto : ∀ h ∈ X, h ≠ 0 → (pull T J h).range = L)
    (C : Rect K) (hc : C ∈ symmSpace (pull T J))
    (u : P3 K) (y : V K) (hy : y ∈ L) : C u ⬝ᵥ y = 0 := by
  by_contra bad
  let F : X →ₗ[K] Dual K (P3 K) :=
    ((dotProductBilin K K (C u)).compRight K).comp ((pull T J).domRestrict X)
  have fi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h eq
    by_contra hn
    obtain ⟨v,rfl⟩ := (onto _ h.property (fun e => hn (Subtype.ext e))).ge hy
    exact bad (DFunLike.congr_fun eq v)
  let M := F.range.dualCoannihilator
  have dim : finrank K M = 1 := by
    have eq := Subspace.finrank_add_finrank_dualCoannihilator_eq F.range
    rw [LinearMap.finrank_range_of_inj fi,dx,show finrank K (P3 K) = 3 by simp [P3]] at eq
    exact Nat.add_left_cancel eq
  have eqker (h : H) (hx : h ∈ X) (hn : h ≠ 0) : (pull T J h).ker = M := by
    have s := (pull T J h).finrank_range_add_finrank_ker
    rw [onto _ hx hn,dl,show finrank K (P3 K) = 3 by simp [P3]] at s
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [dim];omega)
    intro v hv
    apply (Submodule.mem_dualCoannihilator v).mpr
    rintro _ ⟨g,rfl⟩
    have inL : pull T J g.val u ∈ L := by
      by_cases n : g.val = 0
      · rw [n,map_zero,LinearMap.zero_apply];exact L.zero_mem
      exact (onto _ g.property n).le ⟨u,rfl⟩
    obtain ⟨w,ew⟩ := (onto _ hx hn).ge inL
    change C u ⬝ᵥ pull T J g.val v = 0
    rw [hc g.val u v,← ew,hc h v w,LinearMap.mem_ker.mp hv,dotProduct_zero]
  obtain ⟨v,hv,vn⟩ := M.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp dim.ge)
  have sub : X ≤ (T.flip (J v)).ker := by
    intro h hx
    by_cases hn : h = 0
    · rw [hn];exact Submodule.zero_mem _
    exact (eqker h hx hn).ge hv
  have low := (Submodule.finrank_mono sub).trans
    (P.low _ (fun z => vn (inj (z.trans (map_zero J).symm))))
  rw [dx] at low
  contradiction

private theorem no_shared_at [CharZero K] [IsAlgClosed K]
    (P : Physical T) (nl : ∀ h, h ≠ 0 → 2 ≤ finrank K (T h).range)
    {D : Type*} [AddCommGroup D] [Module K D]
    (J : P3 K →ₗ[K] V K) (inj : Function.Injective J) (f : V K) (fn : f ≠ 0)
    (image : J.range = coordinateHyperplane f) (gen : Typical T f) (all : Covers T)
    {B : D →ₗ[K] P3 K →ₗ[K] Rect K} (sig : Signal (symmSpace (pull T J)) B)
    (α : Dual K H) (b c : V K) (an : α ≠ 0) (bn : b ≠ 0)
    (ind : ¬ ∃ t : K, c = t • b)
    (van : ∀ h v, α h = 0 → b ⬝ᵥ T h v = 0 ∧ c ⬝ᵥ T h v = 0) : False := by
  let U := Submodule.span K {b} ⊔ Submodule.span K {c}
  let L := coordinateOrthogonal U
  have off : c ∉ Submodule.span K {b} := by
    intro e
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp e
    exact ind ⟨t,ht.symm⟩
  have dl : finrank K L = 2 := by
    unfold L U
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,Submodule.finrank_sup_span_singleton off,
      finrank_span_singleton bn]
  have inL (h) (hx : h ∈ α.ker) (w : V K) : T h w ∈ L := by
    intro z hz
    obtain ⟨_,hs,_,ht,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hs
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp ht
    change (s • b + t • c) ⬝ᵥ T h w = 0
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,(van h w hx).1,(van h w hx).2,
      smul_zero,smul_zero,zero_add]
  have onto (h) (hx : h ∈ α.ker) (hn : h ≠ 0) : (pull T J h).range = L := by
    have eq : (pull T J h).range = (restrict f (T h)).range := by
      change (T h ∘ₗ J).range = ((T h).domRestrict (coordinateHyperplane f)).range
      rw [LinearMap.range_comp,image,LinearMap.range_domRestrict]
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [dl,eq]; exact P.preserve_two gen.free (nl _ hn))
    rintro _ ⟨u,rfl⟩
    exact inL _ hx _
  have dα : finrank K α.ker = 2 := by
    have hi := α.range.finrank_le.trans_eq (finrank_self K)
    have lo : 1 ≤ finrank K α.range := Submodule.one_le_finrank_iff.mpr
      (fun h => an (LinearMap.range_eq_bot.mp h))
    have d := α.finrank_range_add_finrank_ker
    rw [P.dim] at d
    omega
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp an
  have ni : α i ≠ 0 := hi
  let F := L.mkQ.comp (pull T J i)
  obtain ⟨v,hv,vn⟩ := F.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
    (by rw [Submodule.finrank_quotient,dl];simp [P3]))
  have vi : pull T J i v ∈ L := (Submodule.Quotient.mk_eq_zero _).mp hv
  have whole (h) : pull T J h v ∈ L := by
    let t := α h / α i
    have z : h - t • i ∈ α.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ni,sub_self]
    have m : pull T J (h - t • i) v ∈ L := inL _ z _
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at m
    exact (L.sub_mem_iff_left (L.smul_mem _ vi)).mp m
  apply sig.no_common v vn
  intro d
  apply LinearMap.ext
  intro x
  rw [sig.sym]
  let C := B d x
  have hc : C ∈ symmSpace (pull T J) := sig.inside d ⟨x,rfl⟩
  by_contra n
  apply no_row P all gen.free fn (show C v ≠ 0 from n)
  intro h y hy
  obtain ⟨w,rfl⟩ := image.ge (show y ∈ coordinateHyperplane f from hy)
  change C v ⬝ᵥ pull T J h w = 0
  rw [hc h v w]
  exact invisible P J inj α.ker dα L dl onto C hc w _ (whole h)

variable {I : Type*} [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}

theorem Narrow.no_shared [CharZero K] [IsAlgClosed K] [Uncountable K]
    (A : Narrow a η S) (nl : NoLine a η) (α : Dual K (fullMaps a η)) (b c : V K)
    (an : α ≠ 0) (bn : b ≠ 0) (ind : ¬ ∃ t : K, c = t • b)
    (van : ∀ h v, α h = 0 → b ⬝ᵥ ops a η h v = 0 ∧ c ⬝ᵥ ops a η h v = 0) : False := by
  obtain ⟨f,hf,_,gen,_,J,Q,rd,sig,all⟩ := A.attainment nl ∅ Set.finite_empty
  have fn := (A.data.win.center _ hf).1
  exact no_shared_at A.physical nl J.vecMulLinear (rows_inj J Q rd.core.hR) f fn
    (chart_image f fn J Q rd.core.hR rd.hf) gen all sig α b c an bn ind van

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Narrow.no_shared
