module

public import KernelEscape40

@[expose] public section

/-! A finite set of exceptional rows on one kernel plane cannot meet every simple symmetrizer. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


namespace Rich

variable (A : Rich T)
include A

omit [FiniteDimensional K H] in
theorem no_high [Infinite K] (u : P3 K) (hu : u ∈ highPoint T) : False := by
  classical
  have live : (highPoint T).Nonempty := ⟨_,hu⟩
  have point := point_open live
  obtain ⟨F,hF,fn,rank⟩ := A.simple u hu
  have nn : F.ker ≠ ⊤ := fun h => fn (LinearMap.ker_eq_top.mp h)
  have un : u ≠ 0 := by
    intro e
    have zero : R T u = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨C,_,rfl⟩
      exact e.symm ▸ C.map_zero
    change 3 ≤ finrank K (R T u) at hu
    rw [zero,finrank_bot] at hu
    contradiction
  have dim (B : Rect K) (bn : B ≠ 0) (br : finrank K B.range ≤ 1) : finrank K B.ker = 2 := by
    have h := B.finrank_range_add_finrank_ker
    have nz := Submodule.one_le_finrank_iff.mpr
      (show B.range ≠ ⊥ from fun b => bn (LinearMap.range_eq_bot.mp b))
    rw [show finrank K (P3 K) = 3 by simp [P3]] at h
    omega
  obtain ⟨w,hw,out⟩ : ∃ w ∈ F.ker, w ∉ Submodule.span K {u} := by
    by_contra! no
    have e := Submodule.finrank_mono (show F.ker ≤ Submodule.span K {u} from fun _ h => no _ h)
    rw [dim _ fn rank,finrank_span_singleton un] at e
    contradiction
  have wn : w ≠ 0 := fun h => out (by rw [h];exact Submodule.zero_mem _)
  have line : Submodule.span K {u} ⊔ Submodule.span K {w} = F.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (show u ∈ F.ker from hF.2))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton un,dim _ fn rank]
  let bad := {x : P3 K | x ∈ F.ker ∧ x ≠ 0 ∧ x ∉ highPoint T}
  let U := bad ∩ (insert w (Set.range (fun t : K => u+t • w)))
  have fin : U.Finite := by
    apply (((point u hu w).image (fun t : K => u+t • w)).insert w).subset
    rintro x ⟨h,hx⟩
    rcases hx with e|⟨t,rfl⟩
    · exact Or.inl e
    exact Or.inr ⟨t,h.2.2,rfl⟩
  let _ : Finite U := fin.to_subtype
  have choice (i : U) := A.escape live hF.1 fn rank i.val i.property.1.2.1
    (LinearMap.mem_ker.mp i.property.1.1)
  choose L proper good using choice
  have open' := point.inter (outside_open F.ker)
  obtain ⟨a,aa,an⟩ := point.avoid live (fun _ : Unit => F.ker) (fun _ => nn)
  have nonempty : (highPoint T ∩ {x | x ∉ F.ker}).Nonempty := ⟨a,aa,an ()⟩
  obtain ⟨x,⟨hx,fx⟩,avoid⟩ := open'.avoid nonempty L proper
  obtain ⟨C,hC,cn,small⟩ := A.simple _ hx
  have cx : C x = 0 := hC.2
  have fxn : F x ≠ 0 := fun e => fx (LinearMap.mem_ker.mpr e)
  have outside : C ∉ Submodule.span K {F} := by
    intro h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [LinearMap.smul_apply] at cx
    exact cn (by rw [(smul_eq_zero.mp cx).resolve_right fxn,zero_smul])
  have meet : ∃ z ∈ F.ker ⊓ C.ker, z ≠ 0 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq F.ker C.ker
    have top := (F.ker ⊔ C.ker).finrank_le
    rw [show finrank K (P3 K) = 3 by simp [P3]] at top
    rw [dim _ fn rank,dim _ cn small] at h
    exact (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
      (show 1 ≤ finrank K ↥(F.ker ⊓ C.ker : Submodule K (P3 K)) by omega))
  have avoid' (r : P3 K) (hr : r ∈ (F.ker ⊓ C.ker : Submodule K (P3 K))) (rn : r ≠ 0)
      (axis : r ∈ insert w (Set.range (fun t : K => u+t • w))) : False := by
    have sub : Submodule.span K {F} ⊔ Submodule.span K {C} ≤ Z T r :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hF.1,hr.1⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hC.1,hr.2⟩)
    have two := Submodule.finrank_mono sub
    rw [Submodule.finrank_sup_span_singleton outside,finrank_span_singleton fn] at two
    have miss : r ∉ highPoint T := fun e =>
      (show ∀ a b c : ℕ, 3 ≤ a → 1+1 ≤ b → a+b=c → c ≤ 4 → False by omega) _ _ _
        (show 3 ≤ finrank K (R T r) from e) two (count_kernel (eval r) (symmSpace T)) A.cap
    let i : U := ⟨r,⟨hr.1,rn,miss⟩,axis⟩
    exact good i x fxn (avoid i) C ⟨hC.1,hr.2⟩ cn small cx
  obtain ⟨z,hz,zn⟩ := meet
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (line.ge hz.1)
  obtain ⟨p,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have mem := hz
  rw [← e] at mem zn
  by_cases pn : p = 0
  · rw [pn,zero_smul,zero_add] at mem zn
    have qn : q ≠ 0 := fun z => zn (by rw [z,zero_smul])
    exact avoid' w ((Submodule.smul_mem_iff _ qn).mp mem) wn (Or.inl rfl)
  let r := u + (p⁻¹*q) • w
  have eq : p • r = p • u+q • w := by unfold r;rw [smul_add,smul_smul,mul_inv_cancel_left₀ pn]
  rw [← eq] at mem zn
  exact avoid' r ((Submodule.smul_mem_iff _ pn).mp mem)
    (fun e => zn (by rw [e,smul_zero])) (Or.inr ⟨_,rfl⟩)

end Rich

end
end Length39.Four.Chart
