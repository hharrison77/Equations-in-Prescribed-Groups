# Equations with Prescribed Group — a Lean formalization

A Lean 4 / Mathlib formalization of

> Emmy Noether, *Gleichungen mit vorgeschriebener Gruppe* (Equations with
> Prescribed Group), Math. Ann. **78** (1918), 221–229.

## Layout

| Directory  | Contents |
|------------|----------|
| `lean/`    | The Lean development (a Lake project depending on Mathlib). |
| `sources/` | The paper: `Noether_1918_Equations_with_Prescribed_Group.pdf` (English translation, pp. 116–120 of the reader) and the full reader it was taken from. |
| `tools/`   | Helper programs. `setup_lean.sh` installs elan, the pinned Lean toolchain and the Mathlib cache, then builds. |

## Building

```bash
tools/setup_lean.sh
```

or, with Lean already installed, `cd lean && lake exe cache get && lake build`.
