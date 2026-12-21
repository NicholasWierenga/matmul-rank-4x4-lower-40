module

public import AxisPole40
public import AxisCoordinates40

@[expose] public section

/-! A generic hyperplane with the prescribed signal either has a pole
    or yields the three diagonal pairs. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

variable {T : H →ₗ[K] End K (V K)} {J : P3 K →ₗ[K] V K} {f : V K}
variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable {B : D →ₗ[K] P3 K →ₗ[K] Rect K}

theorem Physical.triple [CharZero K] [IsAlgClosed K]
    (P : Physical T) (all : Covers T) (gen : Typical T f)
    (fn : f ≠ 0) (inj : Function.Injective J) (image : J.range = coordinateHyperplane f)
    (sig : Signal (symmSpace (pull T J)) B) : ∃ X, Triple (pull T J) X := by
  have span : Spanning (pull T J) := by
    intro b bn
    by_contra! no
    apply no_row P all gen.free fn bn
    intro h v hv
    obtain ⟨u,rfl⟩ := image.ge hv
    exact no h u
  obtain ⟨d,hd⟩ := sig.invertible
  obtain ⟨C,hC,cn,one⟩ := sig.rank_one
  obtain ⟨r,rfl⟩ := (sig.full hd).ge hC
  have rn : r ≠ 0 := fun e => cn (by rw [e,map_zero])
  refine ⟨B d,hd,sig.sym d,sig.full hd,span,⟨r,rn,one⟩,?_⟩
  intro x xn low
  have mx : 2 ≤ finrank K ((pull T J).flip x).range :=
    P.high _ (show J x ≠ 0 from fun e => xn (inj (e.trans (map_zero _).symm)))
  exact axis_price span mx hd sig low

variable [CharZero K] [IsAlgClosed K]

def DiagonalPairs (T : H →ₗ[K] End K (V K)) (f : V K) : Prop :=
  ∃ (v : Fin 3 → V K) (h : Fin 3 → H) (b : Fin 3 → V K)
    (α : H ≃ₗ[K] P3 K) (l : V K →ₗ[K] P3 K),
    (∀ i, f ⬝ᵥ v i = 0) ∧
    (∀ i j, l (v i) j = if j = i then 1 else 0) ∧
    (∀ i j, α (h i) j = if j = i then 1 else 0) ∧
    ∀ i g x, f ⬝ᵥ x = 0 → b i ⬝ᵥ T g x = α g i * l x i

theorem Physical.axis_cases (P : Physical T) (all : Covers T) (gen : Typical T f)
    (fn : f ≠ 0) (inj : Function.Injective J) (image : J.range = coordinateHyperplane f)
    (sig : Signal (symmSpace (pull T J)) B)
    (rank : ∀ g, g ≠ 0 → 2 ≤ finrank K (T g).range) :
    (∃ y b : V K, ∃ α : Dual K H, ∃ l : V K, ∃ i : H, Pole T f y b l α i) ∨
      DiagonalPairs T f := by
  obtain ⟨X,A⟩ := P.triple all gen fn inj image sig
  by_cases nz : Transverse X
  · right
    have low (g : H) (ng : g ≠ 0) : 2 ≤ finrank K (pull T J g).range := by
      apply (P.preserve_two gen.free (rank _ ng)).trans
      apply Submodule.finrank_mono
      rintro _ ⟨v,rfl⟩
      obtain ⟨x,hx⟩ := image.ge v.property
      exact ⟨x,congrArg (T g) hx⟩
    obtain ⟨v,h,b,α,l,lv,ah,e⟩ := A.coordinates nz P.dim low
    let m := l.comp J.leftInverse
    have matchL (x : P3 K) : m (J x) = l x := by
      unfold m
      rw [LinearMap.comp_apply,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
    refine ⟨fun i => J (v i),h,b,α,m,fun i => image.le ⟨v i,rfl⟩,?_,ah,?_⟩
    · intro i j
      rw [matchL,lv]
    intro i g x hx
    obtain ⟨w,rfl⟩ := image.ge hx
    rw [matchL]
    exact e i g w
  left
  unfold Transverse at nz
  push Not at nz
  obtain ⟨r,rn,one,z⟩ := nz
  exact A.pole P.dim fn inj image rn one z

variable {I : Type*} [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}

theorem Narrow.axes_of_no_diagonal [Uncountable K] (A : Narrow a η S) (nl : NoLine a η)
    (C : Set K) (fin : C.Finite)
    (none : ∀ f, Typical (ops a η) f → f ≠ 0 → DiagonalPairs (ops a η) f → False) :
    ∃ f, FreeOver C f ∧ Typical (ops a η) f ∧
      ∃ y b : V K, ∃ α : Dual K (fullMaps a η), ∃ l : V K, ∃ i : fullMaps a η,
        Pole (ops a η) f y b l α i := by
  obtain ⟨f,hf,free,gen,c,J,Q,rd,sig,all⟩ := A.attainment nl C fin
  have fn := (A.data.win.center _ hf).1
  exact ⟨f,free,gen,(A.physical.axis_cases all gen fn (rows_inj _ _ rd.core.hR)
    (chart_image _ fn _ _ rd.core.hR rd.hf) sig nl).resolve_right (none f gen fn)⟩

end
end Length39.Four.Relations
