module

public import HigherAlgebra.Operad.CoproductDiagrams
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter2.NerveSimplices

/-!
# Compatible choices of ordinary elements

Let `b : Δ[n] ⟶ N(Fin⁎)` be a chain of finite pointed sets. A lift of `b` to the nerve of the
category of pointed sets with a chosen ordinary element is a choice of an ordinary element in each
set of the chain, compatible with the maps of the chain. We call it a section over `b`.

We show when a section over the restriction of `b` to a simplex `x` of `Δ[n]` extends to exactly one
section over `b`. The first condition is that the map from the first set of the chain to the set at
the first vertex of `x` is inert, so that each ordinary element of the latter has exactly one
preimage. The second condition is that the last chosen element does not go to the basepoint of the
last set of the chain (`existsUnique_section_of_finalArrow`). It holds if `x` contains the last
vertex (`existsUnique_section`).

We also describe the vertices and edges of the nerve over a given pointed set (`vertex`) or map of
pointed sets (`inputEdge`).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory.NerveSimplices (point edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.FinitePointed.ChosenInput

/-! ### Chains with chosen elements -/

section Chains

variable {d n : ℕ}

/-- A chain of pointed sets with a compatible choice of an ordinary element in each. -/
private def chain (F : ComposableArrows FinitePointed.{u} d)
    (e : ∀ k, ULift.{u} (Fin (F.obj k).arity))
    (he : ∀ (k l : Fin (d + 1)) (h : k ⟶ l), (F.map h).toFun (some (e k)) = some (e l)) :
    ComposableArrows ChosenInput.{u} d where
  obj k := ⟨F.obj k, e k⟩
  map {k l} h := ⟨F.map h, he k l h⟩
  map_id k := Subtype.ext (F.map_id k)
  map_comp f g := Subtype.ext (F.map_comp f g)

private theorem exists_eq_chain {F : ComposableArrows FinitePointed.{u} d}
    {γ : ComposableArrows ChosenInput.{u} d} (h : γ ⋙ projection = F) :
    ∃ e he, γ = chain F e he := by
  subst h
  exact ⟨fun k ↦ (γ.obj k).2, fun k l h ↦ (γ.map h).2, rfl⟩

private theorem chain_injective {F : ComposableArrows FinitePointed.{u} d} {e e' he he'}
    (h : chain F e he = chain F e' he') (k) : e k = e' k :=
  eq_of_heq (Sigma.mk.inj (congrArg (fun γ : ComposableArrows ChosenInput.{u} d ↦ γ.obj k) h)).2

private theorem map_none {M N : FinitePointed.{u}} (f : M ⟶ N) : f.toFun none = none := f.map_point

/-- Let `φ` be a monotone map of ordinals. If each ordinary element of `F (φ 0)` has exactly one
preimage in `F 0`, and the last element of the compatible choice `δ` over `φ ⋙ F` does not go to the
basepoint of the last pointed set of `F`, then `δ` extends to exactly one choice over `F`. -/
theorem existsUnique_chain (F : ComposableArrows FinitePointed.{u} n)
    (φ : Fin (d + 1) ⥤ Fin (n + 1))
    (hU : ∀ i, ∃! j, (F.map (homOfLE (Fin.zero_le (φ.obj 0)))).toFun (some j) = some i)
    (δ : ComposableArrows ChosenInput.{u} d) (hδ : δ ⋙ projection = φ ⋙ F)
    (hφ : ∀ i, δ.obj (Fin.last d) = ⟨F.obj (φ.obj (Fin.last d)), i⟩ →
      ∃ k, (F.map (homOfLE (Fin.le_last (φ.obj (Fin.last d))))).toFun (some i) = some k) :
    ∃! γ : ComposableArrows ChosenInput.{u} n, γ ⋙ projection = F ∧ φ ⋙ γ = δ := by
  obtain ⟨e, he, rfl⟩ := exists_eq_chain hδ
  obtain ⟨j, hj, hj'⟩ := hU (e 0)
  have comp {k l m : Fin (n + 1)} (f : k ⟶ l) (g : l ⟶ m) (h : k ⟶ m) (x) :
      (F.map h).toFun x = (F.map g).toFun ((F.map f).toFun x) := by
    rw [Subsingleton.elim h (f ≫ g), F.map_comp]
    rfl
  have hval (k : Fin (d + 1)) :
      (F.map (homOfLE (Fin.zero_le (φ.obj k)))).toFun (some j) = some (e k) := by
    rw [comp (homOfLE (Fin.zero_le (φ.obj 0))) (φ.map (homOfLE (Fin.zero_le k))), hj]
    exact he 0 k (homOfLE (Fin.zero_le k))
  have hg (k : Fin (n + 1)) : ∃ i, (F.map (homOfLE (Fin.zero_le k))).toFun (some j) = some i := by
    refine Option.ne_none_iff_exists'.1 fun h ↦ ?_
    obtain ⟨m, hm⟩ := hφ _ rfl
    have h₁ := comp (homOfLE (Fin.zero_le k)) (homOfLE (Fin.le_last k))
      (homOfLE (Fin.zero_le (Fin.last n))) (some j)
    have h₂ := comp (homOfLE (Fin.zero_le (φ.obj (Fin.last d)))) (homOfLE (Fin.le_last _))
      (homOfLE (Fin.zero_le (Fin.last n))) (some j)
    rw [h, map_none] at h₁
    rw [hval] at h₂
    cases (h₁.symm.trans h₂).trans hm
  choose g hg using hg
  have hgc (k l : Fin (n + 1)) (h : k ⟶ l) : (F.map h).toFun (some (g k)) = some (g l) := by
    rw [← hg, ← hg]
    exact (comp _ _ _ _).symm
  have hge (k) : g (φ.obj k) = e k := Option.some.inj ((hg _).symm.trans (hval k))
  refine ⟨chain F g hgc, ⟨rfl, ?_⟩, ?_⟩
  · obtain rfl : (fun k ↦ g (φ.obj k)) = e := funext hge
    rfl
  · rintro γ ⟨h₁, h₂⟩
    obtain ⟨g', hg', rfl⟩ := exists_eq_chain h₁
    have h₃ (k) : g' (φ.obj k) = e k :=
      chain_injective (F := φ ⋙ F) (e := fun k ↦ g' (φ.obj k))
        (he := fun k l h ↦ hg' _ _ (φ.map h)) (he' := he) h₂ k
    have h₄ (k) : (F.map (homOfLE (Fin.zero_le k))).toFun (some (g' 0)) = some (g' k) := hg' _ _ _
    obtain rfl : g' 0 = j := hj' _ ((h₄ _).trans (congrArg some (h₃ 0)))
    obtain rfl : g' = g := funext fun k ↦ Option.some.inj ((h₄ k).symm.trans (hg k))
    rfl

end Chains

/-! ### Sections over simplices -/

/-- The arrow from the first vertex to the vertex `k` of a simplex of the nerve. -/
@[expose] def initialArrow {n : ℕ} (b : Δ[n] ⟶ FinitePointed.nerve.{u}) (k : Fin (n + 1)) :=
  (yonedaEquiv b : ComposableArrows FinitePointed.{u} n).map (homOfLE (Fin.zero_le k))

/-- The arrow from the vertex `k` to the last vertex of a simplex of the nerve. -/
@[expose] def finalArrow {n : ℕ} (b : Δ[n] ⟶ FinitePointed.nerve.{u}) (k : Fin (n + 1)) :=
  (yonedaEquiv b : ComposableArrows FinitePointed.{u} n).map (homOfLE (Fin.le_last k))

/-- Let `x` be a simplex of `Δ[n]` such that the arrow of `b` from the vertex zero to the first
vertex of `x` is inert, and let `γ` be a compatible choice of ordinary elements over `x` whose last
element does not go to the basepoint. Then `γ` extends to exactly one choice over `Δ[n]`. -/
theorem existsUnique_section_of_finalArrow {n d : ℕ} (b : Δ[n] ⟶ FinitePointed.nerve.{u})
    (x : Δ[d] ⟶ Δ[n]) (hb : IsInert (initialArrow b (yonedaEquiv x 0)))
    (γ : Δ[d] ⟶ CategoryTheory.nerve ChosenInput.{u}) (h : x ≫ b = γ ≫ nerveMap projection)
    (hγ : ∀ i, (yonedaEquiv γ : ComposableArrows ChosenInput.{u} d).obj (Fin.last d) =
      ⟨_, i⟩ → ∃ k, (finalArrow b (yonedaEquiv x (Fin.last d))).toFun (some i) = some k) :
    ∃! g : Δ[n] ⟶ CategoryTheory.nerve ChosenInput.{u},
      b = g ≫ nerveMap projection ∧ x ≫ g = γ := by
  obtain ⟨φ, rfl⟩ : ∃ φ, x = stdSimplex.map φ :=
    ⟨stdSimplex.objEquiv (yonedaEquiv x), yonedaEquiv.injective
      ((yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _)).symm⟩
  obtain ⟨F, rfl⟩ := yonedaEquiv.symm.surjective b
  obtain ⟨δ, rfl⟩ := yonedaEquiv.symm.surjective γ
  rw [SSet.yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_comp,
    yonedaEquiv.symm.injective.eq_iff] at h
  let ψ : Fin (d + 1) ⥤ Fin (n + 1) := φ.toOrderHom.monotone.functor
  have hU (i) : ∃! j, ((show ComposableArrows FinitePointed.{u} n from F).map
      (homOfLE (Fin.zero_le (ψ.obj 0)))).toFun (some j) = some i := by
    rw [initialArrow, Equiv.apply_symm_apply] at hb
    obtain ⟨y, hy, hy'⟩ := hb i
    cases y with
    | none => cases (map_none _).symm.trans hy
    | some y => exact ⟨y, hy, fun z hz ↦ Option.some.inj (hy' _ hz)⟩
  rw [finalArrow, Equiv.apply_symm_apply] at hγ
  obtain ⟨g, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_chain F ψ hU δ h.symm hγ
  refine ⟨(SSet.yonedaEquiv (X := CategoryTheory.nerve _)).symm g, ⟨?_, ?_⟩, fun g' hg' ↦ ?_⟩
  · exact (congrArg _ h₁.symm).trans (SSet.yonedaEquiv_symm_comp
      (X := CategoryTheory.nerve ChosenInput.{u}) (n := ⦋n⦌) g (nerveMap projection)).symm
  · exact (SSet.yonedaEquiv_symm_naturality_left (X := CategoryTheory.nerve _) φ g).trans
      (congrArg _ h₂)
  · obtain ⟨g', rfl⟩ := yonedaEquiv.symm.surjective g'
    rw [SSet.yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_comp,
      SSet.yonedaEquiv.symm.injective.eq_iff, SSet.yonedaEquiv.symm.injective.eq_iff] at hg'
    exact congrArg _ (h₃ g' ⟨hg'.1.symm, hg'.2⟩)

/-- The simplex `x` of `Δ[n]` contains the last vertex, and the arrow from the vertex zero to its
first vertex is inert. Then each section over `x` extends to exactly one section over `Δ[n]`. -/
theorem existsUnique_section {n d : ℕ} (b : Δ[n] ⟶ FinitePointed.nerve.{u})
    (x : Δ[d] ⟶ Δ[n]) (hx : yonedaEquiv x (Fin.last d) = Fin.last n)
    (hb : IsInert (initialArrow b (yonedaEquiv x 0)))
    (γ : Δ[d] ⟶ CategoryTheory.nerve ChosenInput.{u}) (h : x ≫ b = γ ≫ nerveMap projection) :
    ∃! g : Δ[n] ⟶ CategoryTheory.nerve ChosenInput.{u},
      b = g ≫ nerveMap projection ∧ x ≫ g = γ := by
  refine existsUnique_section_of_finalArrow b x hb γ h fun i _ ↦ ?_
  generalize yonedaEquiv x (Fin.last d) = k at hx i ⊢
  subst hx
  have h : finalArrow b (Fin.last n) = 𝟙 _ :=
    (yonedaEquiv b : ComposableArrows FinitePointed.{u} n).map_id (Fin.last n)
  exact ⟨i, by rw [h]; rfl⟩

/-- The arrow from the first vertex to itself is inert. -/
theorem isInert_initialArrow_zero {n : ℕ} (b : Δ[n] ⟶ FinitePointed.nerve.{u}) :
    IsInert (initialArrow b 0) := by
  have h : initialArrow b 0 = 𝟙 _ :=
    (yonedaEquiv b : ComposableArrows FinitePointed.{u} n).map_id 0
  rw [h]
  exact fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩

/-! ### Vertices and edges -/

/-- The vertex of the nerve given by an ordinary element of a pointed set. -/
abbrev vertex (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    (Δ[0] : SSet.{u}) ⟶ CategoryTheory.nerve ChosenInput.{u} :=
  point (C := ChosenInput.{u}) ⟨M, i⟩

/-- The vertex given by an ordinary element of `M` lies over `M`. -/
theorem vertex_projection (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    vertex M i ≫ nerveMap projection = point.{u, u} M :=
  HigherToposTheory.NerveSimplices.point_map projection _

/-- Each vertex over `M` is given by an ordinary element of `M`. -/
theorem exists_eq_vertex {M : FinitePointed.{u}}
    {g : (Δ[0] : SSet.{u}) ⟶ CategoryTheory.nerve ChosenInput.{u}}
    (h : point.{u, u} M = g ≫ nerveMap projection) : ∃ i, g = vertex M i := by
  obtain ⟨⟨N, i⟩, rfl⟩ := HigherToposTheory.NerveSimplices.point_surjective g
  obtain rfl : M = N := HigherToposTheory.NerveSimplices.point_injective
    (h.trans (vertex_projection N i))
  exact ⟨i, rfl⟩

/-- Different ordinary elements give different vertices. -/
theorem vertex_injective (M : FinitePointed.{u}) : Function.Injective (vertex M) := fun _ _ h ↦
  eq_of_heq (Sigma.mk.inj (HigherToposTheory.NerveSimplices.point_injective.{u, u}
    (C := ChosenInput.{u}) h)).2

section inputEdge

variable {M N : FinitePointed.{u}} (α : M ⟶ N) {i : ULift.{u} (Fin M.arity)}
  {j : ULift.{u} (Fin N.arity)}

/-- The edge of the nerve given by a morphism that sends the ordinary element `i` to the ordinary
element `j`. -/
abbrev inputEdge (h : α.toFun (some i) = some j) :
    (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve ChosenInput.{u} :=
  edge.{u, u} (C := ChosenInput.{u}) (x := ⟨M, i⟩) (y := ⟨N, j⟩) ⟨α, h⟩

/-- The edge `inputEdge α h` lies over `α`. -/
theorem inputEdge_projection (h : α.toFun (some i) = some j) :
    inputEdge α h ≫ nerveMap projection = edge.{u, u} α :=
  HigherToposTheory.NerveSimplices.edge_map projection _

/-- The source of the edge given by a morphism that sends `i` to `j` is the vertex of `i`. -/
theorem δ_one_inputEdge (h : α.toFun (some i) = some j) :
    stdSimplex.δ (1 : Fin 2) ≫ inputEdge α h = vertex M i :=
  HigherToposTheory.NerveSimplices.edge_source _

/-- The target of the edge given by a morphism that sends `i` to `j` is the vertex of `j`. -/
theorem δ_zero_inputEdge (h : α.toFun (some i) = some j) :
    stdSimplex.δ (0 : Fin 2) ≫ inputEdge α h = vertex N j :=
  HigherToposTheory.NerveSimplices.edge_target _

/-- Each edge over `α` is given by an ordinary element that `α` does not send to the basepoint. -/
theorem exists_eq_inputEdge {α} {g : (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve ChosenInput.{u}}
    (h : edge.{u, u} α = g ≫ nerveMap projection) :
    ∃ (i : ULift.{u} (Fin M.arity)) (j : ULift.{u} (Fin N.arity))
      (h : α.toFun (some i) = some j), g = inputEdge α h := by
  obtain ⟨⟨M', i⟩, ⟨N', j⟩, β, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists g
  have h' := HigherToposTheory.NerveSimplices.arrow_eq_of_edge_eq
    (h.trans (HigherToposTheory.NerveSimplices.edge_map projection β))
  cases h'
  exact ⟨i, j, β.2, rfl⟩

end inputEdge

private theorem exists_map_le_last {n : ℕ} (F : ComposableArrows FinitePointed.{u} n)
    {a a' c : Fin (n + 1)} (ha : a = a') (hc : c = Fin.last n) (hac : a ≤ c) {i i' j}
    (h : (F.map (homOfLE hac)).toFun (some i) = some j)
    (hi : (⟨F.obj a, i⟩ : ChosenInput.{u}) = ⟨F.obj a', i'⟩) :
    ∃ k, (F.map (homOfLE (Fin.le_last a'))).toFun (some i') = some k := by
  subst ha hc
  obtain rfl := eq_of_heq (Sigma.mk.inj hi).2
  exact ⟨j, h⟩

/-- A variant of `existsUnique_section_of_finalArrow`, where the last element of `γ` extends to a
choice over the edge from the last vertex of `x` to the last vertex of `Δ[n]`. -/
theorem existsUnique_section_of_edge {n d : ℕ} (b : Δ[n] ⟶ FinitePointed.nerve.{u})
    (x : Δ[d] ⟶ Δ[n]) (hb : IsInert (initialArrow b (yonedaEquiv x 0)))
    (γ : Δ[d] ⟶ CategoryTheory.nerve ChosenInput.{u}) (h : x ≫ b = γ ≫ nerveMap projection)
    (κ : Δ[1] ⟶ Δ[n]) (ε : Δ[1] ⟶ CategoryTheory.nerve ChosenInput.{u})
    (hε : κ ≫ b = ε ≫ nerveMap projection) (hκ : yonedaEquiv κ 1 = Fin.last n)
    (hκ' : stdSimplex.δ 1 ≫ κ = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)) ≫ x)
    (hε' : stdSimplex.δ 1 ≫ ε = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)) ≫ γ) :
    ∃! g : Δ[n] ⟶ CategoryTheory.nerve ChosenInput.{u},
      b = g ≫ nerveMap projection ∧ x ≫ g = γ := by
  refine existsUnique_section_of_finalArrow b x hb γ h fun i hi ↦ ?_
  have hmap {m : ℕ} (y : (Δ[m] : SSet.{u}) ⟶ Δ[n]) : ∃ φ, y = stdSimplex.map φ :=
    ⟨stdSimplex.objEquiv (yonedaEquiv y), yonedaEquiv.injective
      ((yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _)).symm⟩
  obtain ⟨φ, rfl⟩ := hmap κ
  obtain ⟨ψ, rfl⟩ := hmap x
  let F : ComposableArrows FinitePointed.{u} n := SSet.yonedaEquiv b
  rw [← Functor.map_comp] at hκ'
  have h₀ : φ.toOrderHom 0 = ψ.toOrderHom (Fin.last d) :=
    congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ Δ[n] ↦ SSet.yonedaEquiv t 0) hκ'
  have h₁ : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (Fin.zero_le 1)
  have h₂ : edge.{u, u} (F.map (homOfLE h₁)) = ε ≫ nerveMap projection := by
    refine Eq.trans (congrArg SSet.yonedaEquiv.symm ?_)
      ((SSet.yonedaEquiv_symm_naturality_left φ (SSet.yonedaEquiv b)).symm.trans
        ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hε))
    exact ComposableArrows.ext₁ rfl rfl rfl
  obtain ⟨i', j, hij, rfl⟩ := exists_eq_inputEdge h₂
  refine exists_map_le_last F h₀ hκ h₁ hij ?_
  refine Eq.trans ?_ hi
  have h₃ : (ComposableArrows.mk₀ ⟨_, i'⟩ : ComposableArrows ChosenInput.{u} 0) =
      (CategoryTheory.nerve ChosenInput.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op
        (SSet.yonedaEquiv γ) :=
    (Equiv.apply_symm_apply
      (SSet.yonedaEquiv (X := CategoryTheory.nerve ChosenInput.{u}) (n := ⦋0⦌)) _).symm.trans
        ((congrArg SSet.yonedaEquiv ((δ_one_inputEdge _ hij).symm.trans hε')).trans
          (SSet.yonedaEquiv_naturality _ _).symm)
  exact congrArg (fun t : ComposableArrows ChosenInput.{u} 0 ↦ t.obj 0) h₃

end HigherAlgebra.FinitePointed.ChosenInput
