module

public import ResponseRows

@[expose] public section

/-! A finite family of linear maps accounts for every rank-two row.
All matrices read at rows assigned the same map have a common lift. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem finite_family {X Y W : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup W] [Module K W] (L : X → Y →ₗ[K] W)
    (small : ∀ y, (Set.range (fun x => L x y)).Finite) : (Set.range L).Finite := by
  let b := Module.finBasis K Y
  let R := fun i => Set.range (fun x => L x (b i))
  let f : (Set.range L) → ((i : Fin (finrank K Y)) → R i) :=
    fun M i => ⟨M.val (b i),by rcases M with ⟨_,⟨x,rfl⟩⟩;exact ⟨x,rfl⟩⟩
  have inj : Function.Injective f := by
    intro M N e
    apply Subtype.ext
    apply b.ext
    intro i
    exact congrArg Subtype.val (congrFun e i)
  have ff (i) : Finite (R i) := (small (b i)).to_subtype
  exact Finite.of_injective f inj

abbrev liftBy (a : Square K I) (η : V K) (v : V K) :=
  (LinearMap.mulLeft K (words a η v)).domRestrict (fullZ a η)

def assign (a : Square K I) (η : V K) (v : lowRows a η) : Read a η →ₗ[K] fullZ a η :=
  (liftBy a η v.val).leftInverse.comp (a.toCoefficients.beta.comp (reading a η v.val))

theorem assigned (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (v : lowRows a η) (F : Read a η) :
    words a η v.val * (assign a η v F).val = a.toCoefficients.beta (matrix a η F v.val) := by
  have nz (z : fullZ a η) (e : liftBy a η v.val z = 0) : z = 0 := by
    have mn : words a η v.val ≠ 0 := fun eq =>
      v.property.1 (words_injective _ _ prep.hη (eq.trans (map_zero _).symm))
    have mem := conductor_le_of_one_mem (B0 a η) _ prep.h1 z.property
    exact Subtype.ext ((prep.hnz _ (words_mem _ _ _) _ mem e).resolve_left mn)
  obtain ⟨z,hz⟩ := full_lifts prep six v.val v.property F
  change liftBy a η v.val z = _ at hz
  change liftBy a η v.val ((liftBy a η v.val).leftInverse
    (a.toCoefficients.beta (matrix a η F v.val))) = _
  rw [← hz,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot'.mpr nz)]

theorem finite_assign (prep : Prepared a η) (six : finrank K (fullZ a η) = 6) :
    (Set.range (assign a η)).Finite := by
  refine finite_family (K:=K) (X:=lowRows a η) (Y:=Read a η) (W:=fullZ a η) (assign a η) ?_
  intro F
  let M := Rank344.M a η
  let m : lowRows a η → M := fun v => ⟨words a η v.val,words_mem a η _⟩
  have mn (v : lowRows a η) : m v ≠ 0 := fun h =>
    v.property.1 (words_injective _ _ prep.hη ((congrArg Subtype.val h).trans (map_zero _).symm))
  have nz : ∀ x ∈ M, ∀ z ∈ fullZ a η, x*z = 0 → x = 0 ∨ z = 0 :=
    fun _ hm _ hz => prep.hnz _ hm _ (conductor_le_of_one_mem _ _ prep.h1 hz)
  let L := (a.toCoefficients.beta.comp (matrix a η F)).comp
    ((words a η).leftInverse.domRestrict M)
  refine finite_factors M (fullZ a η) nz m (fun v => assign a η v F) mn L ?_
  intro v
  change words a η v.val * (assign a η v F).val =
    a.toCoefficients.beta (matrix a η F ((words a η).leftInverse (words a η v.val)))
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (words_injective _ _ prep.hη))]
  exact assigned prep six v F

end
end High39
