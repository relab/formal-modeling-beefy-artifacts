# Formal Modeling and Verification of BEEFY: Journal Artifact

This branch contains the TLA+ specifications, model-checking harnesses, and
TLAPS proofs of the article *Formal Modeling and Verification of BEEFY, a
Protocol for Supporting Light Clients*. The article extends our FORTE 2026
paper, whose artifact is on the branch `main`.

Throughout the article, the TLA+ logo next to a lemma, theorem, property,
invariant, or checked execution links to the line of the module in this branch
that proves, defines, or checks it.

## Structure

```
.
├── MultipleActiveRounds/   # The specification of BEEFY (Sections 3 to 5)
└── RealTime/               # The real-time models of the lag (Section 6)
```

### `MultipleActiveRounds/`

The specification of BEEFY in which an honest validator may be active in
several rounds at a time, as in Polkadot's implementation.

| File | Purpose |
|------|---------|
| `Beefy.tla` | The specification `Spec` (Section 4) |
| `Beefy_inductive.tla` | The inductive invariant `IndInv` and the safety properties `Safe` (Section 5) |
| `Beefy_proofs.tla` | TLAPS proof of `Spec => []IndInv` and of the safety theorems (Section 5.4) |
| `Beefy_liveness_proofs.tla` | TLAPS proofs of the liveness properties (Sections 5.5 and 5.6) |
| `Beefy_figures.tla` | TLAPS proofs that the TLA+ figures of the article match `Beefy.tla` |
| `MC_Beefy.tla`, `MC_Beefy_Safety.*`, `MC_Beefy_Liveness.*` | TLC harness and configurations for the safety and liveness runs (Section 5.2) |
| `Apa_Beefy.tla`, `Apa_MC_Beefy.tla`, `typedefs.tla` | Typed copy of the specification and harness for Apalache (Section 5.2) |
| `Apa_Beefy_inductive.tla` | Apalache harness that checks that `IndInv` is inductive on finite models (Section 5.3) |
| `BeefySingleRound.tla`, `MC_BeefySingleRound.tla`, `MC_BeefySingleRound_FaultyVotes.cfg` | The single-active-round restriction of Polkadot's informal specification and the TLC harness for its deadlock (Section 3.4) |

### `RealTime/`

Three real-time models of BEEFY's round selection without mandatory blocks
(Section 6).

| File | Purpose |
|------|---------|
| `BeefyRT.tla` | The model with faulty votes (`Spec`, called *FaultySpec* in the article) |
| `BeefyRTEveryBlock.tla` | The baseline in which honest validators vote for every block |
| `BeefyRTSilent.tla` | The model with silent faulty validators |
| `BeefyRT_proofs.tla`, `BeefyRTEveryBlock_proofs.tla`, `BeefyRTSilent_proofs.tla` | TLAPS proofs of the receive bounds and lag bounds |
| `BeefyRTSilent_inductive.tla` | The inductive invariant of the model with silent faulty validators |
| `BeefyRTTime_proofs.tla` | TLAPS proofs that time advances in all three models |
| `BeefyRTLadder.tla`, `BeefyRTLadder_proofs.tla` | The adversary's strategy and the TLAPS proof that the lag has no bound (Section 6.5) |
| `MC_AlphaStarWitness*.tla`, `MC_FaultyVoteLag.tla` (and `.cfg`) | TLC harnesses that replay the executions of the examples in Section 6 |
| `ladder/` | Go program that searches the states of the model with faulty votes for the adversary's strategy (Section 8) |

## Running the checks

The proofs were checked with the TLA+ Proof System (TLAPS) built from commit
[`290e5f0`](https://github.com/tlaplus/tlapm/commit/290e5f01c849f285b2ef9d6e119545dec750b76f)
(2026-12-05) of [tlaplus/tlapm](https://github.com/tlaplus/tlapm). The
TLAPS releases are older and do not support the option `--strict`; a later
commit of `main` may prove the obligations too, but we have not checked.
The model-checking runs of the article used TLC 2.19 and Apalache 0.52.1.
The modules use the TLAPS standard library (`TLAPS`, `FiniteSetTheorems`,
`NaturalsInduction`), which TLC also needs on its library path.

- **TLC**: run a harness with its configuration, for example
  `java -DTLA-Library=<tlapm>/lib/tlapm/stdlib -cp tla2tools.jar tlc2.TLC -config MC_Beefy_Safety.cfg MC_Beefy_Safety.tla`.
  Each configuration states in its header what it checks.
- **Apalache**: the header comment of each `Apa_*.tla` harness gives the
  `apalache-mc check` command for each run.
- **TLAPS**: check a proof module with `tlapm`, for example
  `tlapm --strict --nofp --threads 16 Beefy_proofs.tla`. Some obligations are
  close to their timeout; if one fails on a slower machine, rerun with a longer
  timeout (`--stretch 2`).

The Go program in `RealTime/ladder` builds with `go build` and runs its tests
with `go test`.
