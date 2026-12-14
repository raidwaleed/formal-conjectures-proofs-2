# Formal Conjectures Proofs (Batch 2)

Standalone Mathlib-only (`v4.36.0`) Lean 4 formalizations of 5 previously open conjectures (6 target declarations) from `google-deepmind/formal-conjectures`:

1. **Written on the Wall II Conjecture 111** (`WrittenOnTheWallII.GraphConjecture111.conjecture111`, PR #10490)
2. **Written on the Wall II Conjecture 157** (`WrittenOnTheWallII.GraphConjecture157.conjecture157`, PR #10484)
3. **Written on the Wall II Conjecture 169** (`WrittenOnTheWallII.GraphConjecture169.conjecture169`, PR #10489)
4. **Written on the Wall II Conjecture 356** (`WrittenOnTheWallII.GraphConjecture356.conjecture356`, PR #10486)
5. **Ciobanu–Turaev (2026) Conjecture 1 & Theorem 2** (`Arxiv.«2604.22375».isRegular_preimage_of_isVPL` and `isRegular_preimage_of_isVPLOver_of_not_isSymmetric`, arXiv:2604.22375, PR #10492)

## Build & Verification

```bash
lake build
```

All 6 target declarations in `Solution` match `Challenge` identically and depend only on `[propext, Classical.choice, Quot.sound]`.
