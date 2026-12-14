-------------------- MODULE BeefySingleRound --------------------------------
(**************************************************************************)
(* BEEFY with a stricter version of the restriction of Polkadot's         *)
(* informal specification: an honest validator has at most one active     *)
(* round, and it runs the round selection algorithm only once that round  *)
(* has ended, that is, once its highest justified block has reached the   *)
(* round. In the informal specification, the round also ends when the     *)
(* validator receives a justification proof for any block higher than     *)
(* its highest justified block. In Beefy.tla, a validator removes the     *)
(* rounds at or below its highest justified block from its active         *)
(* rounds, so its active round has ended exactly when it has no active    *)
(* round.                                                                 *)
(*                                                                        *)
(* This module extends Beefy.tla and replaces the vote step CastVote(v)   *)
(* by SingleRoundCastVote(v), which votes only when the validator has no  *)
(* active round, and SkipVote(v), which returns a validator with an       *)
(* active round to the "Receive" step without voting. The environment and *)
(* the faulty validators are those of Beefy.tla. The specification has no *)
(* fairness condition: it serves to show that this restriction admits a   *)
(* deadlock (MC_BeefySingleRound.tla).                                    *)
(**************************************************************************)
EXTENDS Beefy

(**************************************************************************)
(* Honest validator $v$ votes as in Beefy.tla, but only if its active     *)
(* round, if any, has ended.                                              *)
(**************************************************************************)
SingleRoundCastVote(v) ==
    /\ activeRounds[v] = {}
    /\ CastVote(v)

(**************************************************************************)
(* Honest validator $v$, whose active round has not ended, does not run   *)
(* the round selection algorithm and returns to the "Receive" step.       *)
(**************************************************************************)
SkipVote(v) ==
    /\ pc[v] = "Vote"
    /\ activeRounds[v] /= {}
    /\ pc' = [pc EXCEPT ![v] = "Receive"]
    /\ UNCHANGED <<activeRounds, bestFinalized, bestJustified, currentMandatory, mandatoryBlocks, votes, height, status, parent, epoch>>

(**************************************************************************)
(* The steps of the honest validators: CorrectStep of Beefy.tla with the  *)
(* restricted vote step.                                                  *)
(**************************************************************************)
SingleRoundCorrectStep ==
    \E v \in HonestValidators :
        \/ \E b \in Blocks :
               \/ ReceiveFinalized(v, b)
               \/ ReceiveJustified(v, b)
        \/ SingleRoundCastVote(v)
        \/ SkipVote(v)

SingleRoundNext == Environment \/ SingleRoundCorrectStep \/ FaultyStep

SingleRoundSpec == Init /\ [][SingleRoundNext]_vars

=============================================================================
