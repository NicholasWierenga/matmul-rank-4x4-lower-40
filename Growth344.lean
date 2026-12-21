module

public import Cap344

@[expose] public section

/-! The first conductor gains at least two dimensions whenever
its dimension is at least two. The proof uses the sharp plane
bound and the common-zero argument for multiplication by scalars. -/
namespace Rect33
open Matrix Module Projection44 MMRank Rank39 Rank344 Rank39.RectKernel
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Rect K I) (η : V K) (hr : Fintype.card I = 32) (n : Normal a η)
include hr n

theorem no_point : HasNoPointWords (M a η) a.toCoefficients.gamma.range := by
  intro w hw hp
  let d : D a η := ⟨w,hp.mem_conductor hw⟩
  let G := {i | w i ≠ 0}
  obtain ⟨L,hl,cols,_⟩ := a.conductor_support_stationary_columns η n.nonzero n.gen d
  have eq : (M a η).map (LinearMap.mulRight K w) = Submodule.span K {w} := by
    apply le_antisymm
    · rintro _ ⟨m,hm,rfl⟩
      obtain ⟨c,hc⟩ := hp.2 m hm
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1,n.one,one_mul _⟩
  change finrank K L = finrank K ((M a η).map (LinearMap.mulRight K w)) at hl
  rw [eq,finrank_span_singleton hp.1] at hl
  have hz := (column_line a hr η n L G cols hl).1
  obtain ⟨C,rfl⟩ := hw
  have hc : C ∈ a.toCoefficients.supportedTests G := by
    rw [Coefficients.mem_supportedTests]
    exact fun _ h => not_not.mp h
  rw [hz] at hc
  exact hp.1 (by rw [show C = 0 from hc,map_zero])

theorem no_invariant : noInvariant (M a η) (E a η) := by
  intro U hu inv
  apply le_bot_iff.mp
  apply invariant_le_of_pointWords _ _ _ n.one (le_antisymm inv (le_mul_of_one_mem _ _ n.one))
  intro x hx p
  exact (no_point a η hr n _
    (mul_conductor_le (M a η) a.toCoefficients.gamma.range (hu hx)) p).elim

theorem first_growth : D a η ≠ ⊥ → finrank K (D a η) < finrank K (E a η) := by
  intro hn
  have le : D a η ≤ E a η := le_mul_of_one_mem _ _ n.one
  by_contra! he
  have eq := Submodule.eq_of_le_of_finrank_le le he
  exact hn (no_invariant a η hr n _ le eq.ge)

theorem loss_at_plane [Infinite K] (hd : 1 ≤ finrank K (D a η)) (x : I → K) (hx : x ∈ M a η)
    (hn : x ≠ 0) (hall : ∀ d ∈ D a η, x*d = 0) : finrank K (E a η) ≤ 2 := by
  let G := {i | active (D a η) i}
  obtain ⟨w,hw,hw0,live⟩ := live_element (D a η) G hd (fun _ hi => hi)
  let d : D a η := ⟨w,hw⟩
  obtain ⟨F,hf,cols,_⟩ := a.conductor_support_stationary_columns η n.nonzero n.gen d
  have hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) F :=
    fun i hi => cols i (live i hi)
  change finrank K F = finrank K ((M a η).map (LinearMap.mulRight K w)) at hf
  have fpos : 1 ≤ finrank K F := by
    rw [hf]
    exact Submodule.one_le_finrank_iff.mpr (Submodule.ne_bot_iff _ |>.mpr
      ⟨w,⟨1,n.one,one_mul _⟩,hw0⟩)
  have fcap : finrank K F ≤ 2 := by
    let T := (LinearMap.mulRight K w).domRestrict (M a η)
    have hk : T.ker ≠ ⊥ := T.ker.ne_bot_iff.mpr
      ⟨⟨x,hx⟩,hall w hw,fun h => hn (congrArg Subtype.val h)⟩
    have ht := T.finrank_range_add_finrank_ker
    rw [sizeM _ _ n.nonzero] at ht
    have cap := Submodule.one_le_finrank_iff.mpr hk
    rw [hf,← LinearMap.range_domRestrict]
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left cap _).trans ht.le)
  have sub := product_support a η G (fun i hi _ h => by_contra (fun he => hi ⟨_,h,he⟩))
  apply (Submodule.finrank_mono sub).trans
  apply (Submodule.finrank_map_le _ _).trans
  by_cases e : finrank K F = 2
  · exact (plane_cap a F e hr η n G hG).1
  have one : finrank K F = 1 := by omega
  rw [(column_line a hr η n F G hG one).1,finrank_bot]
  decide



theorem first_two [IsAlgClosed K] (low : 2 ≤ finrank K (D a η)) :
    finrank K (D a η) + 2 ≤ finrank K (E a η) := by
  by_contra! bad
  have dn := Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (D a η))
  have g := first_growth a η hr n dn
  obtain ⟨x,hx,xn,hh⟩ := common_zero (M a η) (D a η) (E a η)
    (sizeM _ _ n.nonzero) n.one (le_mul_of_one_mem _ _ n.one) rfl (by omega)
    (no_invariant a η hr n) dn
  have small := loss_at_plane a η hr n (by omega) x hx xn hh
  omega

structure Bounds : Prop where
  sum : 8 ≤ finrank K (D a η) + finrank K (Z a η)
  zlow : 4 ≤ finrank K (Z a η)
  zhigh : finrank K (Z a η) ≤ 10
  dhigh : finrank K (D a η) ≤ 4
  ehigh : finrank K (E a η) ≤ 6
  growth : 2 ≤ finrank K (D a η) → finrank K (D a η) + 2 ≤ finrank K (E a η)
  strict : 1 ≤ finrank K (D a η) → finrank K (D a η) < finrank K (E a η)

theorem bounds [IsAlgClosed K] : Bounds a η := by
  have hf := hyper_dim η n.nonzero
  have hf' : finrank K (coordinateHyperplane η) = Fintype.card (Fin 4) - 1 := by
    rw [Fintype.card_fin];omega
  have dz := a.restricted_two_conductor_dimension_sum_bound (coordinateHyperplane η)
    1 (by decide) hf' n.one (by decide)
  simp only [Fintype.card_fin,hr] at dz
  change 48 ≤ finrank K (D a η) + finrank K (Z a η) + 40 at dz
  have cap := rect_strict a η n.nonzero n.regular n.nz
  have g := first_two a η hr n
  have low : 4 ≤ finrank K (Z a η) := by omega
  have grow := second_lower a η n (by omega)
  have le := Submodule.finrank_mono (mul_conductor_le (M a η) (rectB a η))
  rw [rectB_size a η n.nonzero] at le
  change finrank K (M a η * Z a η) ≤ 12 at le
  exact ⟨by omega,low,by omega,by omega,by omega,g,
    fun h => first_growth a η hr n (Submodule.one_le_finrank_iff.mp h)⟩

theorem large [IsAlgClosed K] (z : 7 ≤ finrank K (Z a η)) :
    finrank K (D a η) = 0 ∧ 8 ≤ finrank K (Z a η) ∨
    finrank K (D a η) = 1 ∧ finrank K (Z a η) = 7 ∧ 2 ≤ finrank K (E a η) ∧
      finrank K (E a η) ≤ 3 ∧ finrank K (M a η * Z a η) = 9 ∧
      ∃ L : Submodule K (V K), finrank K L = 1 ∧
        ∀ u, L ≤ blocked (a.secondConductorIntoFamily η) u := by
  have hu : finrank K (Three K) = 3 := by simp [Three]
  have hs : finrank K (V K) = 4 := by simp [V]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have ht := hyper_dim η n.nonzero
    omega
  obtain ⟨ds,_,_,_,_,g,s⟩ := bounds a η hr n
  by_cases zero : finrank K (D a η) = 0
  · exact Or.inl ⟨zero,by omega⟩
  have nz := a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz
  have bound := capacity _ nz hs hf z
  obtain ⟨L,hl,fixed⟩ := rect_fixed a η (by omega) n bound
  have low := second_lower a η n (by omega)
  have high := fixed_cap a η n L hl fixed
  have small := line_small a η n bound L hl fixed
  exact Or.inr ⟨by omega,by omega,by omega,small,by omega,L,hl,fixed⟩

end
end Rect33

#print axioms Rect33.bounds
#print axioms Rect33.large
