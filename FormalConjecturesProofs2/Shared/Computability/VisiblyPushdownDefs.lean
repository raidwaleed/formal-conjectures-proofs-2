/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Computability.DFA
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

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

namespace Arxiv.«2604.22375»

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

end Arxiv.«2604.22375»
