--------------------- MODULE Apa_MC_Beefy ----------------------------------
(**************************************************************************)
(* Apalache harness for model checking the typed copy Apa_Beefy.tla of    *)
(* the BEEFY specification from its initial state, on the same model as   *)
(* the TLC harness MC_Beefy.tla. Apalache checks only behaviors of at     *)
(* most k steps, where k is the value of its option --length; the runs of *)
(* the paper use k = 10, 9, and 8 for three, four, and five blocks.       *)
(*                                                                        *)
(* The safety run checks that Safe, the conjunction of the safety         *)
(* properties, is true in every state reached by at most k steps:         *)
(*                                                                        *)
(*   apalache-mc check --init=Init --inv=Safe --no-deadlock --length=k    *)
(*       Apa_MC_Beefy.tla                                                 *)
(*                                                                        *)
(* A second safety run uses FaultyInit and HonestNext, in which the       *)
(* faulty validators cast all their votes in the initial state (see       *)
(* FaultyInit below).                                                     *)
(*                                                                        *)
(* Apa_Beefy_inductive.tla extends this module and uses its model and     *)
(* its safety properties.                                                 *)
(**************************************************************************)
EXTENDS Apa_Beefy

(**************************************************************************)
(* Model constants:                                                       *)
(*  - MC_HonestValidators and MC_FaultyValidators are the honest and the  *)
(*    faulty validators.                                                  *)
(*  - MC_Quorums contains every set of at least 2f + 1 = 3 of the 4       *)
(*    validators.                                                         *)
(*  - MC_Blocks is the set of blocks and MC_NumBlocks their number.       *)
(*  - MaxEpoch is the largest epoch of the model. Epochs and heights are  *)
(*    natural numbers, bounded for the model by MC_Epochs and MC_Heights. *)
(**************************************************************************)
MC_HonestValidators == {"c1", "c2", "c3"}
MC_FaultyValidators == {"f1"}
MC_Quorums == {{"c1", "c2", "f1"}, {"c1", "c3", "f1"}, {"c2", "c3", "f1"}, {"c1", "c2", "c3"}, {"c1", "c2", "c3", "f1"}}
MC_Blocks == {"b0", "b1", "b2", "b3"}
MC_NumBlocks == 4
MaxEpoch == 2
MC_Epochs == 0..MaxEpoch
MC_Heights == 0..(MC_NumBlocks - 1)

(**************************************************************************)
(* Safety properties                                                      *)
(**************************************************************************)

(**************************************************************************)
(* The five safety properties of the paper, copied from                   *)
(* Beefy_inductive.tla, which also defines their conjunction Safe. Keep   *)
(* them in step with that module.                                         *)
(**************************************************************************)
MandatoryInOrder ==
    \A b \in Blocks :
        Justified(b)
        =>
        (\A c \in Blocks :
            /\ IsMandatory(c)
            /\ height[c] <= height[b]
            =>
            Justified(c))

MandatoryBelowRounds ==
    \A v \in HonestValidators :
        \A r \in activeRounds[v] :
            \A b \in Blocks :
                /\ IsMandatory(b)
                /\ height[b] < r
                => b \in mandatoryBlocks[v]

QuorumFinalized ==
    \A b \in Blocks : Voters(b) \in Quorums => Finalized(b)

JustifiedAgreement ==
    \A b1, b2 \in Blocks :
        /\ Justified(b1)
        /\ Justified(b2)
        /\ height[b1] = height[b2]
        => b1 = b2

FinalizedChain ==
    /\ \A b \in Blocks :
          /\ Finalized(b)
          /\ height[b] > 0
          => /\ Finalized(parent[b])
             /\ height[parent[b]] = height[b] - 1
    /\ \A b1, b2 \in Blocks :
          /\ Finalized(b1)
          /\ Finalized(b2)
          /\ height[b1] = height[b2]
          => b1 = b2

(**************************************************************************)
(* The conjunction of the five safety properties: the invariant of the    *)
(* safety runs and of the run of Apa_Beefy_inductive.tla that checks that *)
(* the inductive invariant implies the safety properties.                 *)
(**************************************************************************)
Safe ==
    /\ MandatoryInOrder
    /\ MandatoryBelowRounds
    /\ QuorumFinalized
    /\ JustifiedAgreement
    /\ FinalizedChain

(**************************************************************************)
(* Faulty votes in the initial state                                      *)
(**************************************************************************)

(**************************************************************************)
(* An encoding of the faulty validators for Apalache in which they cast   *)
(* all their votes in the initial state, as Konnov does for Ben-Or's      *)
(* Byzantine consensus (https://protocols-made-fun.com/ben-or.html).      *)
(* FaultyInit is Init with an arbitrary set of faulty votes, for any      *)
(* blocks, added to the votes for the genesis block, and HonestNext is    *)
(* Next without FaultyStep.                                               *)
(*                                                                        *)
(* The encoding preserves the safety properties. Every guard of Next      *)
(* reads the votes only through Justified, which more votes cannot make   *)
(* false, so every step of Next stays enabled when votes are added. Let a *)
(* behavior of Spec reach a state s in n steps, and let F be the faulty   *)
(* votes of s; then the behavior of FaultyInit and HonestNext that starts *)
(* with F and takes the other steps of the behavior reaches s in at most  *)
(* n steps. Conversely, a vote for a block that is not proposed affects   *)
(* neither a guard nor Safe, since Justified requires a finalized         *)
(* block and every quorum contains an honest validator, which votes only  *)
(* for finalized blocks. Removing these votes from a state that           *)
(* FaultyInit and HonestNext reach gives a state that Spec reaches, by    *)
(* the same steps with each other vote of F cast right after its block is *)
(* proposed. So a run with FaultyInit and HonestNext of k steps checks    *)
(* Safe in every state that Spec reaches in at most k steps, and          *)
(* reports a violation only if Spec has one:                              *)
(*                                                                        *)
(*   apalache-mc check --init=FaultyInit --next=HonestNext --inv=Safe     *)
(*       --no-deadlock --length=k Apa_MC_Beefy.tla                        *)
(**************************************************************************)
FaultyInit ==
    \* Honest validator state
    /\ activeRounds = [v \in HonestValidators |-> {}]
    /\ bestJustified = [v \in HonestValidators |-> gen]
    /\ bestFinalized = [v \in HonestValidators |-> gen]
    /\ currentMandatory = [v \in HonestValidators |-> gen]
    /\ mandatoryBlocks = [v \in HonestValidators |-> {gen}]
    /\ pc = [v \in HonestValidators |-> "Receive"]
    \* non-deterministically initialize the votes with faults
    /\ \E F \in SUBSET [validator: FaultyValidators, block: Blocks] :
           votes = {[validator |-> v, block |-> gen] : v \in Validators} \cup F
    \* Block State
    /\ height = [b \in Blocks |-> 0]
    /\ status = [[b \in Blocks |-> "None"] EXCEPT ![gen] = "Finalized"]
    /\ parent = [b \in Blocks |-> b]
    /\ epoch = [b \in Blocks |-> 0]

HonestNext == Environment \/ CorrectStep

(**************************************************************************)
(* Overrides of the constants and the infinite domains of Beefy.tla.      *)
(**************************************************************************)
OVERRIDE_HonestValidators == MC_HonestValidators
OVERRIDE_FaultyValidators == MC_FaultyValidators
OVERRIDE_Quorums == MC_Quorums
OVERRIDE_Blocks == MC_Blocks
OVERRIDE_Epochs == MC_Epochs
OVERRIDE_Heights == MC_Heights
OVERRIDE_gen == "b0"

=============================================================================
