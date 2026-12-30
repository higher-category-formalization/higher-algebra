module

public import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking
public import HigherToposTheory.Chapter3.MarkedLimits

/-!
# Marked simplicial sets over a vertex of the base

Let `T` be a set of edges of `S`, and let `s` be a vertex of `S` whose degenerate edge is in `T`.
A marked simplicial set `X` with the constant map to `s` is an object `(MarkedOver.const hs).obj X`
of `MarkedOver T`. This file studies the functor `MarkedOver.const hs`.

* It has the right adjoint `MarkedOver.fiber s`. This functor sends `X` to the fiber of `X` over
  `s`. An edge of the fiber is marked if it is marked in `X`. The counit of the adjunction is the
  inclusion of the fiber, and the fiber is a fiber product of marked simplicial sets.
* The point over `s`, with only the degenerate edge marked, is the object `MarkedOver.point hs`. An
  object has a map to it if and only if its map to `S` is constant with value `s`, and this map is
  unique. So the slice category over the point is the category of marked simplicial sets, by the
  functor `MarkedOver.slicePoint hs`.
* It preserves fiber products (`MarkedOver.isPullback_const_map`).
-/

@[expose] public section

open CategoryTheory Limits
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {s : S _⦋0⦌}

/-- The functor that sends a marked simplicial set `X` to `X` with the constant map to `s`. -/
abbrev const (hs : SSet.const s ∈ T) : MarkedSSet.{u} ⥤ MarkedOver T where
  obj X := ⟨MarkedSSetOver.mk X (SSet.const s), fun _ _ ↦ hs⟩
  map α := ObjectProperty.homMk (Over.homMk α (MarkedSSet.hom_ext rfl))

/-! ### The fiber over `s` -/

section

variable (s)

/-- The fiber of an object `X` of `MarkedOver T` over the vertex `s`. Its marked edges are the ones
that are marked in `X`. -/
abbrev fiberObj (X : MarkedOver T) : MarkedSSet.{u} :=
  X.obj.left.comap (pullback.fst X.obj.hom.hom (SSet.const s : Δ[0] ⟶ S))

/-- The inclusion of the fiber over `s`. -/
abbrev fiberι (X : MarkedOver T) : (fiberObj s X).obj ⟶ X.obj.left.obj :=
  pullback.fst X.obj.hom.hom (SSet.const s : Δ[0] ⟶ S)

instance (X : MarkedOver T) : Mono (fiberι s X) :=
  have : Mono (SSet.const s : Δ[0] ⟶ S) := ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  inferInstance

/-- The inclusion of the fiber followed by the map to `S` is constant. -/
theorem fiberι_comp (X : MarkedOver T) : fiberι s X ≫ X.obj.hom.hom = SSet.const s :=
  pullback.condition.trans (SSet.comp_const _ _)

variable {s}

/-- A map to `X` whose image lies over `s` gives a map to the fiber. -/
def fiberLift {A : SSet.{u}} (X : MarkedOver T) (h : A ⟶ X.obj.left.obj)
    (hw : h ≫ X.obj.hom.hom = SSet.const s) : A ⟶ (fiberObj s X).obj :=
  pullback.lift h (SSet.stdSimplex.isTerminalObj₀.from _) (hw.trans (SSet.comp_const _ _).symm)

@[reassoc (attr := simp)]
theorem fiberLift_comp_fiberι {A : SSet.{u}} (X : MarkedOver T) (h : A ⟶ X.obj.left.obj)
    (hw : h ≫ X.obj.hom.hom = SSet.const s) : fiberLift X h hw ≫ fiberι s X = h :=
  pullback.lift_fst _ _ _

/-- A map of marked simplicial sets to `X` whose image lies over `s` gives a map to the fiber. -/
def fiberLiftHom {A : MarkedSSet.{u}} (X : MarkedOver T) (h : A ⟶ X.obj.left)
    (hw : h.hom ≫ X.obj.hom.hom = SSet.const s) : A ⟶ fiberObj s X where
  hom := fiberLift X h.hom hw
  map_mem {e} he := by
    change (e ≫ fiberLift X _ _) ≫ fiberι s X ∈ X.obj.left.marked
    rw [Category.assoc, fiberLift_comp_fiberι]
    exact h.map_mem he

@[reassoc (attr := simp)]
theorem fiberLiftHom_comp_fiberι {A : MarkedSSet.{u}} (X : MarkedOver T) (h : A ⟶ X.obj.left)
    (hw : h.hom ≫ X.obj.hom.hom = SSet.const s) : (fiberLiftHom X h hw).hom ≫ fiberι s X = h.hom :=
  fiberLift_comp_fiberι _ _ hw

/-- Two maps of marked simplicial sets to the fiber are equal if they are equal as maps to `X`. -/
theorem fiber_hom_ext {A : MarkedSSet.{u}} {X : MarkedOver T} {f g : A ⟶ fiberObj s X}
    (h : f.hom ≫ fiberι s X = g.hom ≫ fiberι s X) : f = g :=
  MarkedSSet.hom_ext ((cancel_mono (fiberι s X)).1 h)

/-- The map on the fibers over `s` given by a morphism of `MarkedOver T`. -/
def fiberMap {X Y : MarkedOver T} (f : X ⟶ Y) : fiberObj s X ⟶ fiberObj s Y :=
  fiberLiftHom Y (X.obj.left.comapHom (fiberι s X) ≫ f.hom.left)
    ((Category.assoc _ _ _).trans ((congrArg (fiberι s X ≫ ·) (congrArg (·.hom)
      (Over.w f.hom))).trans (fiberι_comp s X)))

/-- The inclusions of the fibers are compatible with maps. -/
@[reassoc]
theorem fiberMap_comp_fiberι {X Y : MarkedOver T} (f : X ⟶ Y) :
    (fiberMap (s := s) f).hom ≫ fiberι s Y = fiberι s X ≫ f.hom.left.hom :=
  fiberLiftHom_comp_fiberι _ _ _

variable (s) in
/-- The functor that sends an object of `MarkedOver T` to its fiber over `s`. -/
abbrev fiber : MarkedOver T ⥤ MarkedSSet.{u} where
  obj X := fiberObj s X
  map f := fiberMap f
  map_id X := fiber_hom_ext (by
    rw [fiberMap_comp_fiberι, MarkedSSet.id_hom, Category.id_comp]
    exact Category.comp_id _)
  map_comp {X Y Z} f g := fiber_hom_ext (by
    rw [fiberMap_comp_fiberι, MarkedSSet.comp_hom, Category.assoc, fiberMap_comp_fiberι,
      fiberMap_comp_fiberι_assoc]
    rfl)

end

variable (hs : SSet.const s ∈ T)

/-- Maps from the constant object of `X` to `Y` are the maps from `X` to the fiber of `Y`. -/
def constHomEquiv (X : MarkedSSet.{u}) (Y : MarkedOver T) :
    ((const hs).obj X ⟶ Y) ≃ (X ⟶ fiberObj s Y) where
  toFun f := fiberLiftHom Y f.hom.left (congrArg (·.hom) (Over.w f.hom))
  invFun g := ObjectProperty.homMk (Over.homMk (g ≫ Y.obj.left.comapHom _) (MarkedSSet.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (g.hom ≫ ·) (fiberι_comp s Y)).trans
      (SSet.comp_const _ _)))))
  left_inv f := hom_ext (fiberLiftHom_comp_fiberι Y f.hom.left (congrArg (·.hom) (Over.w f.hom)))
  right_inv g := fiber_hom_ext (fiberLiftHom_comp_fiberι Y (g ≫ Y.obj.left.comapHom _) _)

/-- The map to the fiber followed by the inclusion of the fiber is the given map. -/
theorem constHomEquiv_comp_fiberι {X : MarkedSSet.{u}} {Y : MarkedOver T}
    (f : (const hs).obj X ⟶ Y) : (constHomEquiv hs X Y f).hom ≫ fiberι s Y = f.hom.left.hom :=
  fiberLiftHom_comp_fiberι Y f.hom.left (congrArg (·.hom) (Over.w f.hom))

/-- The functor of fibers over `s` is right adjoint to the functor of constant objects. -/
def constFiberAdjunction : const hs ⊣ fiber s :=
  Adjunction.mkOfHomEquiv
    { homEquiv := constHomEquiv hs
      homEquiv_naturality_left_symm _ _ := hom_ext (Category.assoc _ _ _)
      homEquiv_naturality_right {X Y Y'} f g := fiber_hom_ext (by
        rw [constHomEquiv_comp_fiberι, MarkedSSet.comp_hom, Category.assoc, fiberMap_comp_fiberι,
          ← Category.assoc, constHomEquiv_comp_fiberι]
        rfl) }

/-- The bijection on morphisms of the adjunction is `constHomEquiv`. -/
theorem constFiberAdjunction_homEquiv (X : MarkedSSet.{u}) (Y : MarkedOver T) :
    (constFiberAdjunction hs).homEquiv X Y = constHomEquiv hs X Y := by
  rw [constFiberAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The fiber over `s` of the constant object of `X` is `X`. -/
def fiberConstIso (X : MarkedSSet.{u}) : fiberObj s ((const hs).obj X) ≅ X where
  hom := ((const hs).obj X).obj.left.comapHom (fiberι s ((const hs).obj X))
  inv := constHomEquiv hs X ((const hs).obj X) (𝟙 _)
  hom_inv_id := fiber_hom_ext ((Category.assoc _ _ _).trans
    ((congrArg (fiberι s ((const hs).obj X) ≫ ·) (constHomEquiv_comp_fiberι hs (𝟙 _))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  inv_hom_id := MarkedSSet.hom_ext (constHomEquiv_comp_fiberι hs (𝟙 _))

/-- The counit of the adjunction is the inclusion of the fiber. -/
theorem constFiberAdjunction_counit_app (X : MarkedOver T) :
    ((constFiberAdjunction hs).counit.app X).hom.left.hom = fiberι s X := by
  have h := (constFiberAdjunction hs).homEquiv_counit (g := 𝟙 ((fiber s).obj X))
  rw [CategoryTheory.Functor.map_id, Category.id_comp, constFiberAdjunction_homEquiv] at h
  rw [← h]
  exact Category.id_comp _

/-- Let `B` be a marked simplicial set, and let `s` be a vertex of `B`. The fiber over `s` of a
marked simplicial set over `B` is the fiber product with the point `s` of `B`. -/
theorem isPullback_fiber (B : MarkedSSet.{u}) (s : B.obj _⦋0⦌) (X : MarkedOver B.marked) :
    ∃ q : (fiber s).obj X ⟶ MarkedSSet.flat.obj Δ[0],
      IsPullback ((constFiberAdjunction (B.const_mem s)).counit.app X).hom.left q
        (⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩ : X.obj.left ⟶ B)
        (⟨SSet.const s, fun _ ↦ B.const_mem s⟩ : MarkedSSet.flat.obj Δ[0] ⟶ B) := by
  have hd (e : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : e ∈ (MarkedSSet.flat.obj (Δ[0] : SSet.{u})).marked :=
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨⟨pullback.snd _ _, fun _ ↦ hd _⟩, MarkedSSet.isPullback_of_marked_iff ?_ fun e ↦ ?_⟩
  · rw [constFiberAdjunction_counit_app]
    exact IsPullback.of_hasPullback _ _
  · rw [constFiberAdjunction_counit_app]
    exact (and_iff_left (hd _)).symm

/-! ### The slice over the point -/

/-- An object whose map to `S` is constant is the constant object of its marked simplicial set. -/
def constIso (X : MarkedOver T) (h : X.obj.hom.hom = SSet.const s) :
    (const hs).obj X.obj.left ≅ X where
  hom := ObjectProperty.homMk
    (Over.homMk (𝟙 _) (MarkedSSet.hom_ext ((Category.id_comp _).trans h)))
  inv := ObjectProperty.homMk
    (Over.homMk (𝟙 _) (MarkedSSet.hom_ext ((Category.id_comp _).trans h.symm)))
  hom_inv_id := hom_ext (Category.id_comp _)
  inv_hom_id := hom_ext (Category.id_comp _)

/-- The point over `s` in which only the degenerate edge is marked. -/
abbrev point : MarkedOver T := (const hs).obj (MarkedSSet.flat.obj Δ[0])

instance (X : MarkedOver T) : Subsingleton (X ⟶ point hs) :=
  ⟨fun _ _ ↦ hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- An object with a map to the point over `s` has the constant map to `S`. -/
theorem hom_eq_const_of_hom_point {X : MarkedOver T} (f : X ⟶ point hs) :
    X.obj.hom.hom = SSet.const s :=
  (congrArg (·.hom) (Over.w f.hom)).symm.trans (SSet.comp_const _ _)

/-- The map from a constant object to the point. -/
def toPoint (X : MarkedSSet.{u}) : (const hs).obj X ⟶ point hs :=
  (const hs).map ⟨SSet.stdSimplex.isTerminalObj₀.from _, fun _ ↦
    ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- The functor from the slice over the point to marked simplicial sets. It forgets the maps to `S`
and to the point. -/
abbrev slicePoint : Over (point hs) ⥤ MarkedSSet.{u} :=
  Over.forget (point hs) ⋙ (markedEdgesIn T).ι ⋙ Over.forget _

/-- The slice over the point is the category of marked simplicial sets. -/
instance isEquivalence_slicePoint : (slicePoint hs).IsEquivalence where
  faithful := ⟨fun h ↦ Over.OverMorphism.ext (hom_ext (congrArg (·.hom) h))⟩
  full := ⟨fun {X Y} α ↦ ⟨Over.homMk (ObjectProperty.homMk (Over.homMk α (MarkedSSet.hom_ext
    ((congrArg (α.hom ≫ ·) (hom_eq_const_of_hom_point hs Y.hom)).trans
      ((SSet.comp_const _ _).trans (hom_eq_const_of_hom_point hs X.hom).symm)))))
    (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨Over.mk (toPoint hs X), ⟨Iso.refl _⟩⟩⟩

/-- A map in the slice over the point is the constant object of its map of marked simplicial
sets. -/
def constMapSlicePointIso {X Y : Over (point hs)} (f : X ⟶ Y) :
    Arrow.mk ((const hs).map ((slicePoint hs).map f)) ≅ Arrow.mk f.left :=
  Arrow.isoMk (constIso hs X.left (hom_eq_const_of_hom_point hs X.hom))
    (constIso hs Y.left (hom_eq_const_of_hom_point hs Y.hom))
    (hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm))

end

/-! ### Fiber products -/

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

/-- The functor that marks the degenerate edges preserves fiber products. -/
theorem isPullback_flat_map {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {a : B ⟶ D} {b : C ⟶ D}
    (sq : IsPullback f g a b) : IsPullback (MarkedSSet.flat.map f) (MarkedSSet.flat.map g)
      (MarkedSSet.flat.map a) (MarkedSSet.flat.map b) := by
  refine MarkedSSet.isPullback_of_marked_iff sq fun e ↦
    ⟨fun he ↦ ⟨(MarkedSSet.flat.map f).map_mem he, (MarkedSSet.flat.map g).map_mem he⟩, ?_⟩
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have key {E : SSet.{u}} (h : A ⟶ E) (z : E _⦋0⦌) (hz : SSet.const z = e ≫ h) :
      SSet.const (e.app _ v) ≫ h = e ≫ h := by
    rw [← SSet.const_comp, Category.assoc, ← hz, SSet.comp_const]
  exact ⟨e.app _ v, sq.hom_ext (key f x hx) (key g y hy)⟩

/-- The functor that sends a marked simplicial set to the constant object over a vertex preserves
fiber products. -/
theorem isPullback_const_map {s : S _⦋0⦌} (hs : SSet.const s ∈ T) {A B C D : MarkedSSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {a : B ⟶ D} {b : C ⟶ D} (sq : IsPullback f g a b) :
    IsPullback ((const hs).map f) ((const hs).map g) ((const hs).map a) ((const hs).map b) := by
  have hw (t : PullbackCone ((const hs).map a) ((const hs).map b)) :
      t.fst.hom.left ≫ a = t.snd.hom.left ≫ b := congrArg (·.hom.left) t.condition
  refine ⟨⟨hom_ext (congrArg (·.hom) sq.w)⟩, ⟨PullbackCone.IsLimit.mk _ (fun t ↦
    ObjectProperty.homMk (Over.homMk (sq.lift _ _ (hw t)) (MarkedSSet.hom_ext ?_))) (fun t ↦ ?_)
    (fun t ↦ ?_) fun t m h₁ h₂ ↦ ?_⟩⟩
  · exact (SSet.comp_const _ _).trans ((SSet.comp_const _ _).symm.trans
      (congrArg (·.hom) (Over.w t.fst.hom)))
  · exact hom_ext (congrArg (·.hom) (sq.lift_fst _ _ (hw t)))
  · exact hom_ext (congrArg (·.hom) (sq.lift_snd _ _ (hw t)))
  · refine hom_ext (congrArg (·.hom) (sq.hom_ext (k := m.hom.left) (l := sq.lift _ _ (hw t)) ?_ ?_))
    · exact (congrArg (·.hom.left) h₁).trans (sq.lift_fst _ _ _).symm
    · exact (congrArg (·.hom.left) h₂).trans (sq.lift_snd _ _ _).symm

end HigherAlgebra.MarkedOver
