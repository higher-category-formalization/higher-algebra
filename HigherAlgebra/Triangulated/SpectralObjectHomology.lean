module

public import HigherAlgebra.Homology.HomologicalSpectralSequence
public import Mathlib.CategoryTheory.Triangulated.SpectralObject

/-!
# Homology of a spectral object in a triangulated category

Let `X` be a spectral object in a triangulated category, with values `X (i, j)` and connecting maps
`X (j, k) ⟶ X (i, j)⟦1⟧`. A homological functor `G` to an abelian category gives a spectral object
with values `G (X (i, j)⟦n⟧)`. We describe its connecting maps.

For a monotone map `s` from the integers to the indices, the objects `X (s (n - 1), s n)⟦-n⟧` with
the shifted connecting maps are a chain complex. The first page of the homological spectral sequence
is obtained from this complex by the functors `G (-⟦-q⟧)`.

## Main definitions

* `SpectralObject.connecting`: the connecting map of `X`, where the middle indices `j` and `j'` are
  only equal by a hypothesis.
* `SpectralObject.homology`: the spectral object of `X` and `G` in the abelian category.
* `SpectralObject.gradedPiece` and `SpectralObject.gradedDifferential`: the objects
  `X (s (n - 1), s n)⟦-n⟧` and the maps between them.

## Main results

* `SpectralObject.gradedDifferential_comp`: the composite of two differentials is zero.
* `SpectralObject.exists_firstPageIso`: the comparison with the first page.
-/

@[expose] public section

namespace CategoryTheory.Triangulated.SpectralObject

open Category Limits ComposableArrows Pretriangulated

/-! ### Maps to a shifted object -/

section Shift

variable {C : Type*} [Category* C] [HasShift C ℤ] {n n' : ℤ} (hn : 1 + n = n')

/-- The shift by `n` of a map `f` from `y` to the shift of `x` by one, as a map from the shift of
`y` by `n` to the shift of `x` by `n + 1`. -/
abbrev shiftedMap {x y : C} (f : y ⟶ x⟦(1 : ℤ)⟧) : y⟦n⟧ ⟶ x⟦n'⟧ :=
  f⟦n⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) n n' hn).inv.app x

/-- If the composite `f ≫ g⟦1⟧` is zero, then the composite of the shifted maps is zero. -/
theorem shiftedMap_comp_eq_zero [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] {n'' : ℤ}
    (hn' : 1 + n' = n'') {x y z : C} (f : y ⟶ x⟦(1 : ℤ)⟧) (g : x ⟶ z⟦(1 : ℤ)⟧)
    (h : f ≫ g⟦(1 : ℤ)⟧' = 0) : shiftedMap hn f ≫ shiftedMap hn' g = 0 := by
  have e := (shiftFunctorAdd' C (1 : ℤ) n n' hn).inv.naturality g
  dsimp at e
  rw [assoc, ← reassoc_of% e, ← Functor.map_comp_assoc, h, Functor.map_zero, zero_comp]

/-- The shift by `m` of a shifted map is a shifted map for the sum, up to the identifications of the
composites of shifts. -/
theorem shiftFunctorAdd'_hom_app_comp_map_shiftedMap {m k k' : ℤ} (hk : n + m = k)
    (hk' : n' + m = k') {x y : C} (f : y ⟶ x⟦(1 : ℤ)⟧) :
    (shiftFunctorAdd' C n m k hk).hom.app y ≫ (shiftedMap hn f)⟦m⟧' =
      shiftedMap (show 1 + k = k' by lia) f ≫ (shiftFunctorAdd' C n' m k' hk').hom.app x := by
  have e₁ := (shiftFunctorAdd' C n m k hk).hom.naturality f
  have e₂ := shiftFunctorAdd'_assoc_hom_app (1 : ℤ) n m n' k k' hn hk (by lia) x
  dsimp at e₁
  rw [Functor.map_comp, ← reassoc_of% e₁, assoc]
  congr 1
  rw [← cancel_epi ((shiftFunctorAdd' C (1 : ℤ) k k' (by lia)).hom.app x),
    Iso.hom_inv_id_app_assoc, ← reassoc_of% e₂, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, comp_id]

end Shift

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {ι : Type*} [Preorder ι]
  (X : SpectralObject C ι)

/-- The connecting map `X (j', k) ⟶ X (i, j)⟦1⟧` of a spectral object, where `j` and `j'` are
equal. -/
def connecting {i j j' k : ι} (hij : i ≤ j) (hjk : j' ≤ k) (h : j = j') :
    X.ω₁.obj (mk₁ (homOfLE hjk)) ⟶ (X.ω₁.obj (mk₁ (homOfLE hij)))⟦(1 : ℤ)⟧ :=
  X.ω₁.map (homMk₁ (homOfLE h.ge) (𝟙 k) :
      mk₁ (homOfLE hjk) ⟶ mk₁ (homOfLE (h.le.trans hjk))) ≫
    X.δ (homOfLE hij) (homOfLE (h.le.trans hjk))

/-- If the two middle indices are the same, then `connecting` is the connecting map of `X`. -/
theorem connecting_rfl {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    X.connecting hij hjk rfl = X.δ (homOfLE hij) (homOfLE hjk) :=
  (congrArg (· ≫ _) ((congrArg X.ω₁.map (by ext <;> rfl)).trans
    (X.ω₁.map_id (mk₁ (homOfLE hjk))))).trans (id_comp _)

/-- The composite of two connecting maps is zero. -/
theorem connecting_comp_connecting {i j j' k k' l : ι} (hij : i ≤ j) (hjk : j' ≤ k) (hkl : k' ≤ l)
    (h : j = j') (h' : k = k') :
    X.connecting hjk hkl h' ≫ (X.connecting hij hjk h)⟦(1 : ℤ)⟧' = 0 := by
  subst h h'
  rw [connecting_rfl, connecting_rfl]
  -- The connecting map for `j ≤ k ≤ l` factors through the one for `i ≤ k ≤ l`.
  have e := X.δ_naturality (homOfLE (hij.trans hjk)) (homOfLE hkl) (homOfLE hjk) (homOfLE hkl)
    (twoδ₁Toδ₀ (homOfLE hij) (homOfLE hjk) _ rfl) (𝟙 _) rfl
  rw [X.ω₁.map_id, id_comp] at e
  rw [e, assoc, ← Functor.map_comp]
  have h₀ := comp_distTriang_mor_zero₂₃ _ (X.triangle_distinguished (homOfLE hij) (homOfLE hjk))
  exact (congrArg (fun f ↦ _ ≫ f⟦(1 : ℤ)⟧') h₀).trans (by rw [Functor.map_zero, comp_zero])

/-! ### The spectral object in an abelian category -/

section Homology

variable {A : Type*} [Category* A] [Abelian A] (G : C ⥤ A) [G.IsHomological]

/-- The spectral object with values `G (X (i, j)⟦n⟧)` for a homological functor `G`. -/
noncomputable def homology : Abelian.SpectralObject A ι :=
  letI := Functor.ShiftSequence.tautological G ℤ
  X.mapHomologicalFunctor G

/-- The connecting maps of `X.homology G` are the images of the shifted connecting maps of `X`. -/
theorem homology_connecting {i j j' k : ι} (hij : i ≤ j) (hjk : j' ≤ k) (h : j = j') (n n' : ℤ)
    (hn : n + 1 = n') : (X.homology G).connecting hij hjk h n n' hn =
      G.map (shiftedMap ((add_comm 1 n).trans hn) (X.connecting hij hjk h)) := by
  subst h
  rw [Abelian.SpectralObject.connecting_rfl, connecting_rfl]
  let := Functor.ShiftSequence.tautological G ℤ
  refine Eq.trans ?_ (G.map_comp _ _).symm
  dsimp [homology, Triangulated.SpectralObject.mapHomologicalFunctor_δ, Functor.homologySequenceδ,
    Functor.shiftMap, Functor.shiftIso]
  exact congrArg (_ ≫ ·) (id_comp _)

end Homology

/-! ### The first page -/

variable (s : ℤ →o ι)

/-- The object `X (s (n - 1), s n)`, shifted by `-n`. -/
abbrev gradedPiece (n : ℤ) : C :=
  (X.ω₁.obj (mk₁ (homOfLE (s.monotone (show n - 1 ≤ n by lia)))))⟦-n⟧

/-- The map from `X (s (n - 1), s n)⟦-n⟧` to the next object, given by the connecting map. -/
abbrev gradedDifferential {n n' : ℤ} (hn : n' = n - 1) : X.gradedPiece s n ⟶ X.gradedPiece s n' :=
  shiftedMap (by lia) (X.connecting _ _ (congrArg s hn))

/-- The composite of two differentials is zero. -/
theorem gradedDifferential_comp {n n' n'' : ℤ} (hn : n' = n - 1) (hn' : n'' = n' - 1) :
    X.gradedDifferential s hn ≫ X.gradedDifferential s hn' = 0 :=
  shiftedMap_comp_eq_zero _ _ _ _ (X.connecting_comp_connecting _ _ _ _ _)

variable {A : Type*} [Category* A] [Abelian A] (G : C ⥤ A) [G.IsHomological]

/-- The first page of the homological spectral sequence. For every `q` the objects at `(p, q)` are
isomorphic to `G (X (s (p - 1), s p)⟦-p⟧⟦-q⟧)` by the identification of the composite of two shifts
with the shift by the sum. These isomorphisms are compatible with the differentials. -/
theorem exists_firstPageIso (q : ℤ) :
    ∃ κ : ∀ p : ℤ, (X.homology G).imagePage s 1 le_rfl p q ≅ G.obj ((X.gradedPiece s p)⟦-q⟧),
      (∀ p : ℤ, Limits.factorThruImage ((X.homology G).transition s 1 le_rfl p q) ≫ (κ p).hom =
        G.map ((shiftFunctorAdd' C (-p) (-q) (-(p + q)) (by lia)).hom.app _)) ∧
      ∀ (p p' : ℤ) (hp : p' = p - 1) (hq : q = q + 1 - 1) (d),
        (X.homology G).IsImageDifferential s le_rfl hp hq d →
          (κ p).hom ≫ G.map ((X.gradedDifferential s hp)⟦-q⟧') = d ≫ (κ p').hom := by
  have i (p : ℤ) := (X.homology G).isIso_factorThruImage_transition_one s p q
  let a (p : ℤ) := (shiftFunctorAdd' C (-p) (-q) (-(p + q)) (by lia)).app
    (X.ω₁.obj (mk₁ (homOfLE (s.monotone (show p - 1 ≤ p by lia)))))
  let κ (p : ℤ) := (asIso (Limits.factorThruImage
    ((X.homology G).transition s 1 le_rfl p q))).symm ≪≫ G.mapIso (a p)
  have hκ (p : ℤ) : Limits.factorThruImage ((X.homology G).transition s 1 le_rfl p q) ≫ (κ p).hom =
      G.map (a p).hom := IsIso.hom_inv_id_assoc _ _
  refine ⟨κ, hκ, fun p p' hp hq d hd ↦ ?_⟩
  rw [← cancel_epi (Limits.factorThruImage ((X.homology G).transition s 1 le_rfl p q)),
    reassoc_of% hd.1, hκ, reassoc_of% hκ]
  have e : (X.homology G).sourceConnecting s le_rfl hp hq =
      G.map (shiftedMap (by lia) (X.connecting _ _ (congrArg s hp))) :=
    X.homology_connecting G _ _ _ _ _ _
  rw [e]
  exact (G.map_comp _ _).symm.trans ((congrArg G.map
    (shiftFunctorAdd'_hom_app_comp_map_shiftedMap _ (by lia) (by lia) _)).trans (G.map_comp _ _))

end CategoryTheory.Triangulated.SpectralObject
