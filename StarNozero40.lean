module

public import CarrierOne40

@[expose] public section

/-! A nonzero full first-conductor word has no zero divisor
in the multiplier space. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


abbrev carrier (d : Rank344.D a η) := {i | d.val i ≠ 0}

theorem matrix_support (d : Rank344.D a η) (v : V K) :
    Cubic.matrix a η d v ∈ a.toCoefficients.supportedTests (carrier d) := by
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  rw [Cubic.evaluate,Pi.mul_apply,show d.val i = 0 from not_not.mp hi,mul_zero]

theorem annihilator (d : Rank344.D a η) :
    (Cubic.matrix a η d).ker ≤ coordinateOrthogonal (evaluated a η (carrier d)) := by
  intro x hx
  have h := Cubic.evaluate a η d x
  rw [LinearMap.mem_ker.mp hx,map_zero] at h
  change evaluated a η (carrier d) ≤ ((dotProductBilin K K).flip x).ker
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have e := (mul_eq_zero.mp (show words a η x i * d.val i = 0 from
    congrFun h.symm i)).resolve_right hi
  change (a.U i *ᵥ η) ⬝ᵥ x = 0
  rw [dotProduct_comm,← words_apply]
  exact e

theorem core_annihilator (hn : η ≠ 0) (d : Rank344.D a η) :
    coordinateOrthogonal (groupCore a (carrier d)) ≤ (Cubic.matrix a η d).ker := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  apply rowLinearEquiv.injective
  rw [map_zero]
  apply LinearMap.ext
  intro v
  rw [rowLinearEquiv_apply,vecMulLinear_apply,Cubic.symmetric _ _ hn d]
  funext i
  have mem : Cubic.matrix a η d v *ᵥ Pi.single i 1 ∈ groupCore a (carrier d) := by
    intro z
    rw [← mul_vecMulVec]
    exact a.mul_mem_span_of_gamma_supported _ _
      ((Coefficients.mem_supportedTests _ _ _).mp (matrix_support d v)) _
  have h : (Cubic.matrix a η d v *ᵥ Pi.single i 1) ⬝ᵥ x = 0 := hx _ mem
  rwa [dotProduct_comm,dotProduct_mulVec,dotProduct_single,mul_one] at h

theorem stationary_full (hn : η ≠ 0) (d : Rank344.D a η) :
    evaluated a η (carrier d) ≤ groupCore a (carrier d) := by
  intro x hx
  rw [← coordinateOrthogonal_involutive (groupCore a (carrier d))]
  intro y hy
  change y ⬝ᵥ x = 0
  rw [dotProduct_comm]
  exact annihilator d (core_annihilator hn d hy) _ hx

theorem full_injection [IsAlgClosed K] (rect : RectBound K 3 33) (p : Prepared a η)
    (hr : Fintype.card I = 39) (d : Rank344.D a η) (dn : d ≠ 0) :
    Function.Injective (Cubic.matrix a η d) := by
  let G := carrier d
  let H := evaluated a η G
  have sub : H ≤ groupCore a G := stationary_full p.hη d
  have cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) H := by
    intro i hi
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    exact core_le a η p.hη G (p.hgen G i hi (sub (Submodule.subset_span ⟨i,hi,rfl⟩)) x)
  have full := Submodule.finrank_mono
    (matricesColumns_le_of_le_core (Submodule.span K (a.U '' G)) H sub)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin] at full
  have pos : 1 ≤ finrank K H := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show d.val ≠ 0 from fun h => dn (Subtype.ext h))
    obtain ⟨x,hx⟩ := a.exists_normalizing_row η p.hη p.h1
    apply Submodule.one_le_finrank_iff.mpr
    intro eq
    have hm : a.U i *ᵥ η ∈ H := Submodule.subset_span ⟨i,hi,rfl⟩
    rw [eq,Submodule.mem_bot] at hm
    have e := hx i
    rw [hm,dotProduct_zero] at e
    exact zero_ne_one e
  have dim : 3 ≤ finrank K H := by
    by_contra! small
    exact (no_module a rect p.hn hr.le H pos (Nat.le_of_lt_succ small) G cols).not_ge full
  have ker := Submodule.finrank_mono (annihilator d)
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at ker
  change finrank K (Cubic.matrix a η d).ker ≤ 4 - finrank K H at ker
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  by_contra bad
  have three : finrank K H = 3 := by omega
  rw [three] at full
  have small := carrier_one rect p.hn hr H G three cols full
  have mem : (Cubic.matrix a η d).range ≤ a.toCoefficients.supportedTests G := by
    rintro _ ⟨v,rfl⟩
    exact matrix_support d v
  have lim := (Submodule.finrank_mono mem).trans small
  have size := (Cubic.matrix a η d).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at size
  omega

theorem star_nozero [IsAlgClosed K] (rect : RectBound K 3 33) (A : Data a η S n) :
    ProductFree a η := by
  rintro _ ⟨M,hM,rfl⟩ d hd off
  obtain ⟨v,hv⟩ := hyperplaneInput_surjective η A.win.prep.hη ⟨M,hM⟩
  have eq : words a η v = a.toCoefficients.alpha M :=
    congrArg a.toCoefficients.alpha (congrArg Subtype.val hv)
  by_cases zero : d = 0
  · exact Or.inr zero
  left
  let w : Rank344.D a η := ⟨d,hd⟩
  have kill : Cubic.matrix a η w v = 0 := by
    apply a.gamma_injective
    rw [Cubic.evaluate,map_zero,eq]
    exact off
  have h := full_injection rect A.win.prep A.size w (fun e => zero (congrArg Subtype.val e))
  exact eq.symm.trans ((congrArg (words a η) (h (kill.trans (map_zero _).symm))).trans (map_zero _))

end
end Length39.Three
#print axioms Length39.Three.star_nozero
