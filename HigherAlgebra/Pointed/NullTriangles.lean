module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategories.CellExtension
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Pointed.ZeroObjects
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.SheafPlusUnit
import HigherToposTheory.Chapter7.IteratedLoopObjects
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Factorizations through zero objects

A null triangle from `X` to `Y` is a triangle in a quasicategory from `X` to `Y` whose middle vertex
is a zero object. It is a factorization of its long edge through a zero object. Null triangles with
fixed ends form a simplicial set over the mapping space from `X` to `Y`.

All vertices of this simplicial set are initial. So any two null triangles are joined by exactly one
morphism of its homotopy category, and the long edges of two null triangles are joined by a
preferred path class.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories (triangle_app_zero triangle_app_one triangle_app_two)
open LeanFormalizations.Quasicategories (IsZero IsInitial IsFinal cylinderMappingFiber
  cylinderMappingFiberInclusion cylinderMappingFiberHomEquiv leftCylinderEndpoint
  cylinderMappingFiberHomEquiv_uncurry cylinderMappingFiber_kanComplex
  quasicategoryIsofibrations_pre_of_mono exists_edge_representative_of_innerFibration
  kanComplex_iff_quasicategory_and_isGroupoid cylinderMappingFiberMap
  cylinderMappingFiberMap_comp_fst exists_edge_of_homotopyCategory_hom
  quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C : SSet.{u}} (X Y : C _⦋0⦌)

/-- The simplicial set of all triangles from `X` to `Y` through a zero object. A simplex is a family
of triangles together with the family of long edges in the mapping space. -/
@[expose] noncomputable def nullTriangles : SSet.{u} :=
  fullSubcategory (pullback ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C)
    (cylinderMappingFiberInclusion X Y)) fun t =>
      IsZero C ((pullback.fst ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C)
        (cylinderMappingFiberInclusion X Y) ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app
          (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv t))

/-- The inclusion of `K` into the product `A ⊗ K` at a vertex of `A`. -/
private noncomputable abbrev slice {A : SSet.{u}} (a : A _⦋0⦌) (K : SSet.{u}) : K ⟶ A ⊗ K :=
  lift (SSet.const a) (𝟙 K)

/-- The vertices of the inner horn. -/
private def hornVertex (i : Fin 3) : (Λ[2, 1] : SSet.{u}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm i, by
    rw [SSet.mem_horn_iff, Ne, Set.eq_univ_iff_forall]
    intro h
    have h₀ := h 0
    have h₂ := h 2
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at h₀ h₂
    obtain ⟨j, hj⟩ := h₀.resolve_right (by decide)
    obtain ⟨k, hk⟩ := h₂.resolve_right (by decide)
    obtain rfl : j = k := Fin.ext (by lia)
    exact absurd (hj.symm.trans hk) (by decide)⟩

/-- A simplex of the inner horn is constant at an end or it starts or ends at the middle vertex. -/
private theorem horn_cases {m : ℕ} (t : (Λ[2, 1] : SSet.{u}) _⦋m⦌) :
    (t = (SSet.const (hornVertex 0) : Δ[m] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 _)) ∨
      t = (SSet.const (hornVertex 2) : Δ[m] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 _))) ∨
    (Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op t = hornVertex 1 ∨
    (Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op t = hornVertex 1 := by
  let e := SSet.stdSimplex.asOrderHom t.1
  have hv (k : Fin (m + 1)) (i : Fin 3) (h : e k = i) :
      (Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op t = hornVertex i := by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
    exact h
  have hc (i : Fin 3) (h : ∀ k, e k = i) :
      t = (SSet.const (hornVertex i) : Δ[m] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 _)) :=
    Subtype.ext (SSet.stdSimplex.ext _ _ h)
  have h₀ (k) : e 0 ≤ e k := e.monotone (Fin.zero_le k)
  have h₁ (k) : e k ≤ e (Fin.last m) := e.monotone (Fin.le_last k)
  by_cases ha : e 0 = 1
  · exact .inr (.inl (hv _ _ ha))
  by_cases hb : e (Fin.last m) = 1
  · exact .inr (.inr (hv _ _ hb))
  left
  by_cases hb₀ : e (Fin.last m) = 0
  · exact .inl (hc 0 fun k => le_antisymm (hb₀ ▸ h₁ k) (Fin.zero_le _))
  by_cases ha₂ : e 0 = 2
  · exact .inr (hc 2 fun k => le_antisymm (Fin.le_last _) (ha₂ ▸ h₀ k))
  refine absurd (Set.eq_univ_iff_forall.2 fun i => ?_) t.2
  have ha₀ : e 0 = 0 := by revert ha ha₂; generalize e 0 = z; revert z; decide
  have hb₂ : e (Fin.last m) = 2 := by
    revert hb hb₀; generalize e (Fin.last m) = z; revert z; decide
  fin_cases i
  exacts [.inl ⟨0, ha₀⟩, .inr rfl, .inl ⟨_, hb₂⟩]

variable {X Y}

/-- Extension of a family over the boundary of a simplex to a family over the simplex. -/
private theorem exists_family [C.Quasicategory] (n : ℕ) (b : (Δ[2] : SSet.{u}) ⊗ ∂Δ[n + 1] ⟶ C)
    (h₀ : slice (SSet.stdSimplex.obj₀Equiv.symm 0) _ ≫ b = SSet.const X)
    (h₂ : slice (SSet.stdSimplex.obj₀Equiv.symm 2) _ ≫ b = SSet.const Y)
    (hz : ∀ v, IsZero C (b.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1, v))) :
    ∃ F : (Δ[2] : SSet.{u}) ⊗ Δ[n + 1] ⟶ C, _ ◁ ∂Δ[n + 1].ι ≫ F = b ∧
      slice (SSet.stdSimplex.obj₀Equiv.symm 0) _ ≫ F = SSet.const X ∧
      slice (SSet.stdSimplex.obj₀Equiv.symm 2) _ ≫ F = SSet.const Y := by
  let K (j : Option Bool) : SSet.{u} := j.elim ((Λ[2, 1] : SSet.{u}) ⊗ ∂Δ[n + 1]) fun _ => Δ[n + 1]
  let i (j : Option Bool) : K j ⟶ (Λ[2, 1] : SSet.{u}) ⊗ Δ[n + 1] := match j with
    | none => _ ◁ ∂Δ[n + 1].ι
    | some false => slice (hornVertex 0) _
    | some true => slice (hornVertex 2) _
  let g (j : Option Bool) : K j ⟶ C := match j with
    | none => Λ[2, 1].ι ▷ _ ≫ b
    | some false => SSet.const X
    | some true => SSet.const Y
  have vertex (m : ℕ) (k : Fin (m + 1)) (s : (Δ[n + 1] : SSet.{u}) _⦋m⦌) :
      ∃ v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, v.1 = (Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op s :=
    ⟨⟨_, by rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩, rfl⟩
  have ends (z : Fin 3) (Z : C _⦋0⦌)
      (h : slice (SSet.stdSimplex.obj₀Equiv.symm z) _ ≫ b = SSet.const Z) (m : ℕ)
      (x : ((Λ[2, 1] : SSet.{u}) ⊗ ∂Δ[n + 1]) _⦋m⦌) (y : (Δ[n + 1] : SSet.{u}) _⦋m⦌)
      (hxy : (_ ◁ ∂Δ[n + 1].ι : _ ⟶ (Λ[2, 1] : SSet.{u}) ⊗ _).app _ x =
        (slice (hornVertex z) _).app _ y) :
      (Λ[2, 1].ι ▷ _ ≫ b).app _ x = (SSet.const Z : Δ[n + 1] ⟶ C).app _ y := by
    obtain ⟨t, s⟩ := x
    obtain rfl : t = _ := congrArg Prod.fst hxy
    exact ConcreteCategory.congr_hom (congr_app h (op ⦋m⦌)) s
  have h02 (m : ℕ) (x y : (Δ[n + 1] : SSet.{u}) _⦋m⦌) :
      (slice (hornVertex 0) _).app _ x ≠ (slice (hornVertex 2) _).app _ y := fun h => by
    have := congrArg (fun z => SSet.stdSimplex.asOrderHom z.1.1 0) h
    exact absurd (show (0 : Fin 3) = 2 from this) (by decide)
  obtain ⟨G, hG⟩ := Quasicategories.exists_extension_of_family i g (by
    rintro (_ | _ | _) (_ | _ | _) m x y hxy
    · have h₁ := congrArg (fun z : ((Λ[2, 1] : SSet.{u}) ⊗ Δ[n + 1]) _⦋m⦌ => z.1) hxy
      have h₂ := congrArg (fun z : ((Λ[2, 1] : SSet.{u}) ⊗ Δ[n + 1]) _⦋m⦌ => z.2) hxy
      exact congrArg _ (Prod.ext h₁ (Subtype.ext h₂))
    · exact ends 0 X h₀ m x y hxy
    · exact ends 2 Y h₂ m x y hxy
    · exact (ends 0 X h₀ m y x hxy.symm).symm
    · rfl
    · exact absurd hxy (h02 m x y)
    · exact (ends 2 Y h₂ m y x hxy.symm).symm
    · exact absurd hxy.symm (h02 m y x)
    · rfl) (by
    rintro m ⟨t, s⟩
    rcases horn_cases t with (rfl | rfl) | h | h
    · exact .inl ⟨some false, s, rfl⟩
    · exact .inl ⟨some true, s, rfl⟩
    · obtain ⟨v, hv⟩ := vertex m 0 s
      exact .inr (.inl ⟨none, (hornVertex 1, v), Prod.ext h.symm hv, (hz v).1⟩)
    · obtain ⟨v, hv⟩ := vertex m (Fin.last m) s
      exact .inr (.inr ⟨none, (hornVertex 1, v), Prod.ext h.symm hv, (hz v).2⟩))
  have hr := (SSet.innerAnodyneExtensions.horn_ι (n := 2) (i := 1)
    (by decide) (by decide)).rlp_pre (Q := C) ∂Δ[n + 1].ι
      (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (curry b) ∂Δ[n + 1].ι ((pre Λ[2, 1].ι).app C) (curry G) := ⟨by
    rw [curry_pre_app, ← curry_natural_left]
    exact congrArg curry (hG none).symm⟩
  obtain ⟨F, hF, hF'⟩ := (hr.sq_hasLift sq).exists_lift
  have hG' : Λ[2, 1].ι ▷ _ ≫ uncurry F = G := by
    rw [← uncurry_pre_app, hF', uncurry_curry]
  exact ⟨uncurry F, by rw [← uncurry_natural_left, hF, uncurry_curry],
    (congrArg (slice (hornVertex 0) _ ≫ ·) hG').trans (hG (some false)),
    (congrArg (slice (hornVertex 2) _ ≫ ·) hG').trans (hG (some true))⟩

namespace nullTriangles

/-- The underlying triangles of a family of null triangles. -/
noncomputable def triangle : nullTriangles X Y ⟶ (ihom (Δ[2] : SSet.{u})).obj C :=
  (fullSubcategory _ _).ι ≫ pullback.fst _ _

/-- The map that sends a null triangle to its long edge. -/
noncomputable def longEdge : nullTriangles X Y ⟶ cylinderMappingFiber X Y :=
  (fullSubcategory _ _).ι ≫ pullback.snd _ _

/-- The long edge of a null triangle is its face opposite to the middle vertex. -/
@[reassoc]
theorem triangle_pre_δ : triangle (X := X) (Y := Y) ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app C =
    longEdge ≫ cylinderMappingFiberInclusion X Y :=
  (Category.assoc _ _ _).trans ((congrArg ((fullSubcategory _ _).ι ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)

/-- The middle vertex of a null triangle is a zero object. -/
theorem isZero_middle (t : (nullTriangles X Y) _⦋0⦌) :
    IsZero C ((triangle ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) t) :=
  (mem_fullSubcategory_obj_zero _ _).1 t.2

/-- Construct a family of null triangles from its triangles and its long edges. -/
theorem exists_lift {K : SSet.{u}} (T : K ⟶ (ihom (Δ[2] : SSet.{u})).obj C)
    (a : K ⟶ cylinderMappingFiber X Y)
    (h : T ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app C = a ≫ cylinderMappingFiberInclusion X Y)
    (hz : ∀ v : K _⦋0⦌,
      IsZero C ((T ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) v)) :
    ∃ t : K ⟶ nullTriangles X Y, t ≫ triangle = T ∧ t ≫ longEdge = a := by
  refine ⟨SSet.Subcomplex.lift (pullback.lift T a h)
    (range_le_fullSubcategory_of_vertices _ _ fun v => ?_), pullback.lift_fst T a h,
    pullback.lift_snd T a h⟩
  have := hz v
  rw [← pullback.lift_fst T a h, Category.assoc] at this
  exact this

instance : Mono (cylinderMappingFiberInclusion X Y) := by
  have : Mono (SSet.const (Y := C ⊗ C) (X, Y) : (Δ[0] : SSet.{u}) ⟶ C ⊗ C) :=
    ⟨fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact inferInstanceAs (Mono (pullback.fst (LeanFormalizations.Quasicategories.arrowEndpoints C)
    (SSet.const (Y := C ⊗ C) (X, Y) : (Δ[0] : SSet.{u}) ⟶ C ⊗ C)))

instance : Mono (triangle (X := X) (Y := Y)) :=
  inferInstanceAs (Mono ((fullSubcategory _ _).ι ≫
    pullback.fst _ (cylinderMappingFiberInclusion X Y)))

private theorem mappingFiber_ends {K : SSet.{u}} (a : K ⟶ cylinderMappingFiber X Y) :
    slice (SSet.stdSimplex.obj₀Equiv.symm 0) K ≫ uncurry (a ≫ cylinderMappingFiberInclusion X Y) =
      SSet.const X ∧
    slice (SSet.stdSimplex.obj₀Equiv.symm 1) K ≫ uncurry (a ≫ cylinderMappingFiberInclusion X Y) =
      SSet.const Y := by
  have h := (cylinderMappingFiberHomEquiv X Y a).2
  rw [cylinderMappingFiberHomEquiv_uncurry] at h
  exact h

private theorem triangle_ends :
    triangle (X := X) (Y := Y) ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C = SSet.const X ∧
    triangle (X := X) (Y := Y) ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 2) C =
      SSet.const Y := by
  have h := mappingFiber_ends (longEdge (X := X) (Y := Y))
  rw [← triangle_pre_δ, ← comp_evalAtVertex, ← comp_evalAtVertex, Category.assoc, Category.assoc,
    pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex] at h
  exact h

/-- All null triangles start at `X`. -/
theorem triangle_evalAtVertex_zero :
    triangle (X := X) (Y := Y) ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C = SSet.const X :=
  triangle_ends.1

/-- All null triangles end at `Y`. -/
theorem triangle_evalAtVertex_two :
    triangle (X := X) (Y := Y) ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 2) C = SSet.const Y :=
  triangle_ends.2

/-- A family of triangles from `X` to `Y` is a family of null triangles if all middle vertices are
zero objects. -/
theorem exists_lift_of_ends {K : SSet.{u}} (T : K ⟶ (ihom (Δ[2] : SSet.{u})).obj C)
    (h₀ : T ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C = SSet.const X)
    (h₂ : T ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 2) C = SSet.const Y)
    (hz : ∀ v : K _⦋0⦌,
      IsZero C ((T ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) v)) :
    ∃ t : K ⟶ nullTriangles X Y, t ≫ triangle = T := by
  let U := T ≫ (pre (SSet.stdSimplex.δ (1 : Fin 3))).app C
  have hU₀ : U ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 0) C = SSet.const X := by
    rw [Category.assoc, pre_app_comp_evalAtVertex]; exact h₀
  have hU₂ : U ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C = SSet.const Y := by
    rw [Category.assoc, pre_app_comp_evalAtVertex]; exact h₂
  rw [comp_evalAtVertex] at hU₀ hU₂
  let a := (cylinderMappingFiberHomEquiv X Y).symm ⟨uncurry U, hU₀, hU₂⟩
  have ha : uncurry U = uncurry (a ≫ cylinderMappingFiberInclusion X Y) := by
    have := cylinderMappingFiberHomEquiv_uncurry X Y a
    rwa [Equiv.apply_symm_apply] at this
  obtain ⟨t, ht, -⟩ := exists_lift T a (uncurry_injective ha) hz
  exact ⟨t, ht⟩

/-- A triangle from `X` to `Y` whose middle vertex is a zero object is a null triangle. -/
theorem exists_of_triangle (T : (Δ[2] : SSet.{u}) ⟶ C)
    (h₀ : T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = X)
    (h₂ : T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 2) = Y)
    (hz : IsZero C (T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) :
    ∃ t : (nullTriangles X Y) _⦋0⦌,
      triangle.app (op ⦋0⦌) t = SSet.functionSpaceVertexEquiv _ C T := by
  have w (j : Fin 3) : SSet.const (SSet.functionSpaceVertexEquiv _ C T) ≫
      evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm j) C =
        (SSet.const (T.app _ (SSet.stdSimplex.obj₀Equiv.symm j)) : (Δ[0] : SSet.{u}) ⟶ C) := by
    rw [SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
  obtain ⟨t, ht⟩ := exists_lift_of_ends (X := X) (Y := Y) (SSet.const
    (SSet.functionSpaceVertexEquiv _ C T) : (Δ[0] : SSet.{u}) ⟶ _) (by rw [w, h₀]) (by rw [w, h₂])
    fun v => by
      rw [w]
      simpa using hz
  exact ⟨SSet.yonedaEquiv t, by rw [← SSet.yonedaEquiv_comp, ht, SSet.yonedaEquiv_const]⟩

/-- If there is a zero object, then there is a null triangle between any two objects. -/
theorem nonempty [C.Quasicategory] {z : C _⦋0⦌} (hz : IsZero C z) (X Y : C _⦋0⦌) :
    Nonempty ((nullTriangles X Y) _⦋0⦌) := by
  obtain ⟨i⟩ := ((SimplicialMap.isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  obtain ⟨a, -⟩ := exists_edge_of_homotopyCategory_hom (t.from (SSet.HomotopyCategory.mk X))
  obtain ⟨b, -⟩ := exists_edge_of_homotopyCategory_hom (i.to (SSet.HomotopyCategory.mk Y))
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom
    (SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk b)
  obtain ⟨T⟩ := compStruct_of_homMk_comp_eq hc.symm
  exact ⟨(exists_of_triangle _ (triangle_app_zero T) (triangle_app_two T)
    (by rw [triangle_app_one T]; exact hz)).choose⟩

/-- Every null triangle is an initial vertex of the simplicial set of null triangles. -/
theorem isInitial [C.Quasicategory] (t : (nullTriangles X Y) _⦋0⦌) :
    IsInitial (nullTriangles X Y) t := by
  refine LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 fun n f _ => ?_
  have hv (v : (Δ[n + 1] : SSet.{u}) _⦋0⦌) : ∃ w : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, w.1 = v :=
    ⟨⟨v, by rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩, rfl⟩
  have hz (v) : IsZero C ((uncurry (f ≫ triangle)).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 1, v)) := by
    have : IsZero C ((f ≫ triangle ≫ evalAtVertex _ C).app _ v) := isZero_middle (f.app _ v)
    rw [← Category.assoc, comp_evalAtVertex] at this
    exact this
  obtain ⟨F, hF, hF₀, hF₂⟩ := exists_family n (uncurry (f ≫ triangle))
    (by rw [← comp_evalAtVertex, Category.assoc, triangle_evalAtVertex_zero, SSet.comp_const])
    (by rw [← comp_evalAtVertex, Category.assoc, triangle_evalAtVertex_two, SSet.comp_const]) hz
  rw [← uncurry_curry F] at hF₀ hF₂
  obtain ⟨T, hT⟩ := exists_lift_of_ends (curry F) ((comp_evalAtVertex _ _).trans hF₀)
    ((comp_evalAtVertex _ _).trans hF₂) (fun v => by
      obtain ⟨w, rfl⟩ := hv v
      have := hz w
      rw [← hF] at this
      rw [comp_evalAtVertex, uncurry_curry]
      exact this)
  refine ⟨T, ?_⟩
  rw [← cancel_mono triangle, Category.assoc, hT, ← curry_natural_left, hF]
  exact curry_uncurry _

section

variable [C.Quasicategory]

/-- The map to the mapping space is an isofibration. -/
theorem quasicategoryIsofibrations_longEdge :
    SSet.quasicategoryIsofibrations (longEdge (X := X) (Y := Y)) := by
  have := cylinderMappingFiber_kanComplex X Y
  have hp := SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasPullback
    ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C) (cylinderMappingFiberInclusion X Y))
      (quasicategoryIsofibrations_pre_of_mono _ C)
  have hq : (pullback ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C)
      (cylinderMappingFiberInclusion X Y)).Quasicategory := by
    have := ((SSet.quasicategoryIsofibrations_iff _).1 hp).1
    exact SSet.quasicategory_of_innerFibration
      (pullback.snd ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C)
        (cylinderMappingFiberInclusion X Y))
  refine SSet.quasicategoryIsofibrations.comp_mem _ _ ?_ hp
  refine @quasicategoryIsofibrations_fullSubcategory_ι _ hq _ ⟨fun e h => ?_⟩
  exact isZero_of_nonempty_iso h ⟨(SSet.mapHomotopyCategory (pullback.fst _ _ ≫
    evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C)).mapIso e⟩

instance : (nullTriangles X Y).Quasicategory := by
  have := cylinderMappingFiber_kanComplex X Y
  have := ((SSet.quasicategoryIsofibrations_iff _).1
    (quasicategoryIsofibrations_longEdge (X := X) (Y := Y))).1
  exact SSet.quasicategory_of_innerFibration (longEdge (X := X) (Y := Y))

private theorem nonempty_unique_hom (s t : (nullTriangles X Y) _⦋0⦌) :
    Nonempty (Unique (SSet.HomotopyCategory.mk s ⟶ SSet.HomotopyCategory.mk t)) := by
  obtain ⟨e, h₁, h₀⟩ := (isInitial s).exists_hom t
  have := subsingleton_homotopyCategory_hom_of_isInitial (isInitial s) t
  exact ⟨⟨⟨SSet.HomotopyCategory.homMk (SSet.Edge.mk e h₁ h₀)⟩, fun _ => Subsingleton.elim _ _⟩⟩

/-- Any two null triangles are joined by exactly one morphism of the homotopy category. -/
@[no_expose] noncomputable instance (s t : (nullTriangles X Y) _⦋0⦌) :
    Unique (SSet.HomotopyCategory.mk s ⟶ SSet.HomotopyCategory.mk t) :=
  (nonempty_unique_hom s t).some

/-- The path class that joins the long edges of two null triangles. It is the image of the unique
morphism between the null triangles. -/
noncomputable def path (s t : (nullTriangles X Y) _⦋0⦌) :
    SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) s) ⟶
      SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t) :=
  (SSet.mapHomotopyCategory longEdge).map
    (default : SSet.HomotopyCategory.mk s ⟶ SSet.HomotopyCategory.mk t)

@[simp]
theorem path_self (t : (nullTriangles X Y) _⦋0⦌) : path t t = 𝟙 _ :=
  (congrArg _ (Subsingleton.elim _ _)).trans ((SSet.mapHomotopyCategory _).map_id _)

@[reassoc (attr := simp)]
theorem path_comp (r s t : (nullTriangles X Y) _⦋0⦌) : path r s ≫ path s t = path r t :=
  ((SSet.mapHomotopyCategory longEdge).map_comp _ _).symm.trans
    (congrArg _ (Subsingleton.elim _ _))

/-- The path class between two null triangles as an isomorphism. -/
@[expose, simps] noncomputable def pathIso (s t : (nullTriangles X Y) _⦋0⦌) :
    SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) s) ≅
      SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t) where
  hom := path s t
  inv := path t s

/-- The image of any edge of null triangles is the path class. -/
theorem homMk_map_longEdge {s t : (nullTriangles X Y) _⦋0⦌} (e : SSet.Edge s t) :
    SSet.HomotopyCategory.homMk (e.map longEdge) = path s t :=
  congrArg (SSet.mapHomotopyCategory longEdge).map
    (Subsingleton.elim (SSet.HomotopyCategory.homMk e) default)

/-- Every edge in the path class lifts to an edge of null triangles. -/
theorem exists_edge_of_homMk_eq {s t : (nullTriangles X Y) _⦋0⦌}
    (e : SSet.Edge (longEdge.app (op ⦋0⦌) s) (longEdge.app (op ⦋0⦌) t))
    (h : SSet.HomotopyCategory.homMk e = path s t) : ∃ f : SSet.Edge s t, f.map longEdge = e := by
  have := cylinderMappingFiber_kanComplex X Y
  have := ((SSet.quasicategoryIsofibrations_iff _).1
    (quasicategoryIsofibrations_longEdge (X := X) (Y := Y))).1
  obtain ⟨f⟩ : Nonempty (SSet.Edge s t) :=
    have ⟨e, h₁, h₀⟩ := (isInitial s).exists_hom t
    ⟨SSet.Edge.mk e h₁ h₀⟩
  obtain ⟨f', hf, -⟩ := exists_edge_representative_of_innerFibration longEdge f e
    ((homMk_map_longEdge f).trans h.symm)
  exact ⟨f', hf⟩

/-- Every edge of the mapping space that starts at the long edge of a null triangle lifts to an edge
of null triangles. -/
theorem exists_edge_of_edge (s : (nullTriangles X Y) _⦋0⦌) {d : (cylinderMappingFiber X Y) _⦋0⦌}
    (e : SSet.Edge (longEdge.app (op ⦋0⦌) s) d) :
    ∃ t : (nullTriangles X Y) _⦋0⦌, longEdge.app (op ⦋0⦌) t = d ∧
      ∃ f : SSet.Edge s t, (f.map longEdge).edge = e.edge := by
  have := cylinderMappingFiber_kanComplex X Y
  have := ((kanComplex_iff_quasicategory_and_isGroupoid (cylinderMappingFiber X Y)).1 this).2
  obtain ⟨l, h₁, h₂, -⟩ := ((quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges
    (longEdge (X := X) (Y := Y))).1 quasicategoryIsofibrations_longEdge).2
      (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm e.edge) (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, e.src_eq])
      ((isIso_homMk_iff_nonempty_invStruct _).1 (IsGroupoid.all_isIso _))
  have hs := congrArg SSet.yonedaEquiv h₁
  have he := congrArg SSet.yonedaEquiv h₂
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at hs
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at he
  refine ⟨_, ?_, SSet.Edge.mk (SSet.yonedaEquiv l) hs rfl, he⟩
  rw [SSet.δ_naturality_apply, he, e.tgt_eq]

end

/-- A functor that preserves zero objects acts on null triangles. -/
theorem exists_map {D : SSet.{u}} (F : C ⟶ D) (hF : ∀ z, IsZero C z → IsZero D (F.app (op ⦋0⦌) z)) :
    ∃ μ : nullTriangles X Y ⟶ nullTriangles (F.app (op ⦋0⦌) X) (F.app (op ⦋0⦌) Y),
      μ ≫ triangle = triangle ≫ (ihom (Δ[2] : SSet.{u})).map F ∧
        μ ≫ longEdge = longEdge ≫ cylinderMappingFiberMap F X Y := by
  refine exists_lift _ _ ?_ fun v => ?_
  · have h : cylinderMappingFiberMap F X Y ≫ cylinderMappingFiberInclusion _ _ =
        cylinderMappingFiberInclusion X Y ≫ (ihom (Δ[1] : SSet.{u})).map F :=
      cylinderMappingFiberMap_comp_fst F X Y
    rw [Category.assoc, Category.assoc, h, ← triangle_pre_δ_assoc]
    exact congrArg (triangle ≫ ·) ((pre (SSet.stdSimplex.δ (1 : Fin 3))).naturality F)
  · have h : triangle (X := X) (Y := Y) ≫ (ihom (Δ[2] : SSet.{u})).map F ≫
        evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) D =
          (triangle ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C) ≫ F := by
      rw [Category.assoc, ihom_map_comp_evalAtVertex]
    rw [Category.assoc, h]
    exact hF _ (isZero_middle v)

end nullTriangles

end HigherAlgebra.Pointed
