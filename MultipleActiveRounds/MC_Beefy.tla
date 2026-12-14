--------------------- MODULE MC_Beefy ----------------------------------------
(**************************************************************************)
(* TLC model-checking harness for the BEEFY specification. It checks the  *)
(* full specification Spec of Beefy.tla: Propose may fork at any          *)
(* proposed block, and Finalize extends the finalized chain. The          *)
(* safety properties MandatoryInOrder and                                 *)
(* MandatoryBelowRounds and the inductive invariant IndInv come from      *)
(* Beefy_inductive.tla; the chain properties and the liveness properties  *)
(* are restated below, since the modules that define them depend on the   *)
(* TLAPS proof modules. Safety and liveness are checked in separate runs, *)
(* the safety run first: MC_Beefy_Safety.cfg checks only invariants, and  *)
(* MC_Beefy_Liveness.cfg only temporal properties.                        *)
(**************************************************************************)
EXTENDS Beefy_inductive, FiniteSets, TLC

(**************************************************************************)
(* Model-checking constants. MC_Beefy_Safety.cfg and                      *)
(* MC_Beefy_Liveness.cfg override the constants of Beefy.tla with the     *)
(* definitions below, and replace the infinite domains Heights and Epochs *)
(* by finite ones, so that the quantifiers in Next and TypeOK range over  *)
(* finite sets.                                                           *)
(*                                                                        *)
(*  - c1, c2, c3, f1 are the validators and b0, ..., b10 the blocks.      *)
(*  - MC_HonestValidators and MC_FaultyValidators are the honest and the  *)
(*    faulty validators.                                                  *)
(*  - MC_Quorums contains every set of at least 2f + 1 = 3 of the 4       *)
(*    validators.                                                         *)
(*  - MC_Blocks is the set of blocks.                                     *)
(*  - MC_Symmetry is a symmetry set, sound for safety checking only.      *)
(*  - MaxEpoch is the largest epoch of the model. Epochs and heights are  *)
(*    natural numbers, bounded for the model by MC_Epochs and MC_Heights. *)
(**************************************************************************)
CONSTANTS c1, c2, c3, f1
CONSTANTS b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10

MC_HonestValidators == {c1, c2, c3}
MC_FaultyValidators == {f1}
MC_Quorums == {{c1, c2, f1}, {c1, c3, f1}, {c2, c3, f1}, {c1, c2, c3}, {c1, c2, c3, f1}}
MC_Blocks == {b0, b1, b2, b3}
MC_Symmetry == Permutations(MC_HonestValidators)

MaxEpoch == 2
MC_Epochs == 0..MaxEpoch
MC_Heights == 0..(Cardinality(MC_Blocks) - 1)

(**************************************************************************)
(* Specifications of the two runs. The safety run checks MC_Spec, which   *)
(* is Spec. The liveness run checks MC_WeakSpec, whose fairness condition *)
(* MC_WeakL is L with weak instead of strong fairness for                 *)
(* ReceiveJustified, since TLC checks strong fairness far more slowly.    *)
(* Strong fairness implies weak fairness, so Spec implies MC_WeakSpec: a  *)
(* property that holds for MC_WeakSpec also holds for Spec, but a         *)
(* violation that TLC reports for MC_WeakSpec need not be a behavior of   *)
(* Spec.                                                                  *)
(**************************************************************************)
MC_Spec == Spec

MC_WeakL ==
    /\ \A b \in Blocks : WF_vars(Finalize(b))
    /\ \A v \in HonestValidators : WF_vars(CastVote(v))
    /\ \A v \in HonestValidators : \A b \in Blocks :
            /\ WF_vars(ReceiveFinalized(v, b))
            /\ WF_vars(ReceiveJustified(v, b))

MC_WeakSpec == Init /\ [][Next]_vars /\ MC_WeakL

(**************************************************************************)
(* The safety run (MC_Beefy_Safety.cfg) checks TypeOK and Safe, the       *)
(* conjunction of the five safety properties of the paper, which          *)
(* Beefy_inductive.tla defines; the liveness run (MC_Beefy_Liveness.cfg)  *)
(* checks the three liveness properties of the paper, defined below.      *)
(**************************************************************************)

(**************************************************************************)
(* Liveness property: whenever a proposed block has a finalized parent,   *)
(* some block at its height is eventually finalized. The block itself     *)
(* need not be finalized, since a block on another fork at the same       *)
(* height may be finalized first.                                         *)
(**************************************************************************)
FinalizationProgress ==
    \A b \in Blocks : Proposed(b) /\ Finalized(parent[b])
        ~> \E c \in Blocks : Finalized(c) /\ height[c] = height[b]

(**************************************************************************)
(* Auxiliary invariants. They are not properties of the paper, but sanity *)
(* checks of the model.                                                   *)
(**************************************************************************)

(**************************************************************************)
(* Every block stored in $mandatoryBlocks[v]$ by an honest validator $v$  *)
(* is mandatory and justified.                                            *)
(**************************************************************************)
MandatorySet ==
    \A v \in HonestValidators : \A b \in mandatoryBlocks[v] :
        /\ IsMandatory(b)
        /\ Justified(b)

(**************************************************************************)
(* Every mandatory block at or below the best justified block of an       *)
(* honest validator $v$ is stored in $mandatoryBlocks[v]$.                *)
(**************************************************************************)
AllMandatoryBlocksStored ==
    \A v \in HonestValidators : \A b \in Blocks :
        /\ IsMandatory(b)
        /\ height[b] <= height[bestJustified[v]]
        => b \in mandatoryBlocks[v]

(**************************************************************************)
(* Every proposed block other than genesis has a proposed parent one      *)
(* height below it.                                                       *)
(**************************************************************************)
ProposedChain ==
    \A b \in Blocks :
        /\ Proposed(b)
        /\ height[b] > 0
        =>
        /\ Proposed(parent[b])
        /\ height[parent[b]] = height[b] - 1

(**************************************************************************)
(* No two finalized blocks share a height. This property is guaranteed by *)
(* the finality layer, which Finalize models.                             *)
(**************************************************************************)
NoConflictingFinalizedBlocks ==
    \A b_1, b_2 \in Blocks :
        /\ height[b_1] = height[b_2]
        /\ Finalized(b_1)
        /\ Finalized(b_2)
        => b_1 = b_2

(**************************************************************************)
(* Every active round of an honest validator is the height of a           *)
(* finalized block.                                                       *)
(**************************************************************************)
ActiveRoundFinalized ==
    \A v \in HonestValidators : \A r \in activeRounds[v] : \E b \in Blocks :
        /\ Finalized(b)
        /\ r = height[b]

(**************************************************************************)
(* Every active round of an honest validator $v$ lies above its best      *)
(* justified block and at or below its best finalized block.              *)
(**************************************************************************)
ActiveRoundsInView ==
    \A v \in HonestValidators : \A r \in activeRounds[v] :
        height[bestJustified[v]] < r /\ r <= height[bestFinalized[v]]

(**************************************************************************)
(* Properties of mandatory blocks of the paper. The safety properties     *)
(* MandatoryInOrder and MandatoryBelowRounds come from                    *)
(* Beefy_inductive.tla; the liveness properties are restated below.       *)
(**************************************************************************)

(**************************************************************************)
(* Liveness property: every mandatory block is eventually justified. The  *)
(* leads-to $P ~> Q$ is defined as $[](P => <>Q)$.                        *)
(**************************************************************************)
MandatoryJustified ==
    \A b \in Blocks : IsMandatory(b) ~> Justified(b)

(**************************************************************************)
(* Liveness property: every justified mandatory block is eventually       *)
(* received by every honest validator.                                    *)
(**************************************************************************)
MandatoryAccepted ==
    \A b \in Blocks : IsMandatory(b) /\ Justified(b)
        ~> \A v \in HonestValidators : b \in mandatoryBlocks[v]

(**************************************************************************)
(* Some block other than genesis is eventually justified. This is not a   *)
(* property of the paper, but a sanity check of the model.                *)
(**************************************************************************)
BlockEventuallyJustified ==
    <>\E b \in Blocks : Justified(b) /\ b /= gen

=============================================================================
