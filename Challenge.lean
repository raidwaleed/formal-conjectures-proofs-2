/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Challenge Statements for Six Theorems (WOWII 111, 157, 169, 356 and Ciobanu–Turaev Theorem 2 & Conjecture 1)

This standalone challenge module imports only `Mathlib` and states six theorems adapted from
`google-deepmind/formal-conjectures` PRs #10484, #10486, #10489, #10490, and #10492:
four graph inequalities from Ermelinda DeLaViña's *Written on the Wall II* (Conjectures 111,
157, 169, 356) and two regularity theorems for visibly pushdown group preimages from
Laura Ciobanu and Vladimir Turaev's *Visibly pushdown languages in groups* (arXiv:2604.22375,
Theorem 2 and Conjecture 1).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of pendant vertices (vertices of degree one) of `G`. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods. -/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- Maximum cardinality of an independent subset contained in `B`. -/
noncomputable def indepNumOn (G : SimpleGraph α) [DecidableRel G.Adj]
    (B : Finset α) : ℕ :=
  by
    classical
    exact (B.powerset.filter fun (A : Finset α) => G.IsIndepSet (A : Set α)).sup Finset.card

/-- Distance from a vertex to a finite set. -/
noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- `distEven G v` counts the vertices at even distance from `v` in `G`. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end SimpleGraph

/-- The role of a letter in a visibly pushdown alphabet. -/
inductive VPLetter
  | call
  | int
  | ret
  deriving DecidableEq

/-- A nondeterministic visibly pushdown automaton over the alphabet `α`, with states `σ` and stack
symbols `Γ`. -/
structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  kind : α → VPLetter
  start : Set σ
  accept : Set σ
  call : σ → α → Set (σ × Γ)
  int : σ → α → Set σ
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

/-- One step of `M` between configurations (state, stack). -/
def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

/-- `M.Run c w d` holds when reading the word `w` can take `M` from `c` to `d`. -/
def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

/-- The language of `M`. -/
def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

@[simp]
theorem run_nil {c d : σ × List Γ} : M.Run c [] d ↔ d = c :=
  Iff.rfl

theorem run_cons {c d : σ × List Γ} {a : α} {w : List α} :
    M.Run c (a :: w) d ↔ ∃ e, M.Step c a e ∧ M.Run e w d :=
  Iff.rfl

theorem run_append {c d : σ × List Γ} {u v : List α} :
    M.Run c (u ++ v) d ↔ ∃ e, M.Run c u e ∧ M.Run e v d := by
  induction u generalizing c with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, run_cons, ih]
    constructor
    · rintro ⟨e, he, f, hf, hd⟩
      exact ⟨f, ⟨e, he, hf⟩, hd⟩
    · rintro ⟨f, ⟨e, he, hf⟩, hd⟩
      exact ⟨e, he, f, hf, hd⟩

theorem mem_accepts {w : List α} :
    w ∈ M.accepts ↔ ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept :=
  Iff.rfl

end VPA

namespace Language

variable {α : Type*}

/-- `L` is a visibly pushdown language over the split `kind`. -/
def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

/-- `L` is a visibly pushdown language. -/
def IsVPL (L : Language α) : Prop :=
  ∃ kind : α → VPLetter, L.IsVPLOver kind

end Language

namespace Arxiv2604_22375

variable {G : Type*} [Group G]

/-- The group element of a letter of `Σ`. -/
def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

/-- The formal inverse of a letter of `Σ`. -/
def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

/-- The canonical projection `π : Σ* → G`. -/
def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

/-- The full preimage `π⁻¹(S) ⊆ Σ*` of a set `S ⊆ G`. -/
def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

/-- A split of `Σ` into call, internal and return letters is symmetric. -/
def IsSymmetric {X : Set G} (kind : X × Bool → VPLetter) : Prop :=
  (∀ a, kind a = .call → ¬IsOfFinOrder (letterVal a)) ∧
    (∀ a, kind a = .call → kind (letterInv a) = .ret) ∧
    (∀ a, kind a = .ret → kind (letterInv a) = .call)

end Arxiv2604_22375

namespace WrittenOnTheWallII.GraphConjecture111

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Written on the Wall II, Conjecture 111: For every nonempty finite connected simple graph `G`,
let `S` be the set of vertices of maximum degree in the complement `Gᶜ` (minimum degree in `G`),
let `NS` be the set of vertices adjacent in `Gᶜ` to at least one vertex in `S`, and let `l G` be
the average over all vertices `v` of the independence number of the open neighborhood `N_G(v)`.
Then the independence number `α(G)` satisfies `α(G) ≤ ⌈1 + |NS| · (l(G) − 1)⌉`. -/
theorem conjecture111 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture111

namespace WrittenOnTheWallII.GraphConjecture157

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Written on the Wall II, Conjecture 157: For every nonempty finite connected simple graph `G`,
let `R v` be the set of vertices at distance `radius(G)` from `v`, and let `maxE` be the maximum,
over all central vertices `v` (`eccent v = radius G`), of the number of edges of `G` with both
endpoints in `R v`. Then `|pendantVertices G| + √(2 · maxE) ≤ Ls G`, where `Ls G` is the maximum
number of leaves over all spanning trees of `G`. -/
theorem conjecture157 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  sorry

end WrittenOnTheWallII.GraphConjecture157

namespace WrittenOnTheWallII.GraphConjecture169

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Written on the Wall II, Conjecture 169: For every finite connected simple graph `G` with at
least two vertices, let `maxDistEven` and `minDistEven` be the maximum and minimum over all
vertices `v` of `distEven G v` (the number of vertices at even distance from `v`). Then
`1 + maxDistEven − minDistEven ≤ Ls G`, where `Ls G` is the maximum spanning-tree leaf count. -/
theorem conjecture169 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  sorry

end WrittenOnTheWallII.GraphConjecture169

namespace WrittenOnTheWallII.GraphConjecture356

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Written on the Wall II, Conjecture 356: For every finite tree `T` with more than two vertices,
let `L` be the set of leaves (degree-1 vertices) of `T` and let `P` be the set of vertices at
positive distance from `L` (non-leaves). Then the average distance from `P` to `L`, multiplied by
the size of `T.center`, is at most the total domination number `T.totalDominationNumber`. -/
theorem conjecture356 (T : SimpleGraph α) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card α) :
    let L : Set α := {v | T.degree v = 1}
    let P := Finset.univ.filter fun v => 0 < distToSet T v L
    (T.center.ncard : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) / P.card ≤
      T.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture356

namespace Arxiv2604_22375

variable {G : Type*} [Group G]

/-- Ciobanu–Turaev (2026, arXiv:2604.22375), Theorem 2 (formalized): Let `G` be a group generated
by a finite set `X`, let `π : (X × Bool)* → G` be the evaluation projection, and let `kind` be a
visibly pushdown partition of `X × Bool` that is *not symmetric* (symmetry requires every call
letter to have infinite order and formal inversion to swap call and return letters). If the full
preimage `π⁻¹(S)` of `S ⊆ G` is a visibly pushdown language over `kind`, then `π⁻¹(S)` is regular. -/
theorem isRegular_preimage_of_isVPLOver_of_not_isSymmetric (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) (hkind : ¬IsSymmetric kind)
    (S : Set G) (h : (preimage X S).IsVPLOver kind) : (preimage X S).IsRegular := by
  sorry

/-- Ciobanu–Turaev (2026, arXiv:2604.22375), Conjecture 1 (proved): Removing the non-symmetry
assumption of Theorem 2, if `G` is finitely generated by `X` and the full preimage `π⁻¹(S)` of
`S ⊆ G` is a visibly pushdown language over *any* alphabet partition `kind` (symmetric or not),
then `π⁻¹(S)` is a regular language. -/
theorem isRegular_preimage_of_isVPL (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (S : Set G) (h : (preimage X S).IsVPL) :
    (preimage X S).IsRegular := by
  sorry

end Arxiv2604_22375
