------------------------- MODULE BeefyRTEveryBlock --------------------------
(**************************************************************************)
(* The baseline round selection of the real-time analysis: every honest   *)
(* validator votes for every finalized block it receives. The model is    *)
(* that of BeefyRT.tla with this voting rule instead of BEEFY's bounded   *)
(* jump: the steps of the honest validators (HonestNext) are replaced by  *)
(* EveryBlockHonestNext, and the steps of the environment and of the      *)
(* faulty validators are those of BeefyRT.tla. The history variables of   *)
(* BeefyRT.tla stay at their initial values.                              *)
(*                                                                        *)
(* When a validator receives a finalized height $h$, it votes for every   *)
(* height above its previous finalized height up to $h$, so its vote for  *)
(* a height is sent exactly when it first receives that height. As in     *)
(* BEEFY, the round of each vote stays active until the justified height  *)
(* of the validator reaches or passes it.                                 *)
(**************************************************************************)
EXTENDS BeefyRT

(**************************************************************************)
(* Validator $v$ receives the finalized height $h$, at least $delta$      *)
(* after it was finalized, and votes for every height it has not received *)
(* before, up to $h$; these heights become active rounds.                 *)
(**************************************************************************)
EveryBlockReceiveFinalized(v, h) ==
    /\ bestFinalized[v] < h
    /\ h <= fin
    /\ finTime[h] + delta <= now
    /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
    /\ voteTime' = [voteTime EXCEPT ![v] =
                      [x \in Heights |-> IF bestFinalized[v] < x /\ x <= h
                                         THEN now
                                         ELSE voteTime[v][x]]]
    /\ activeRounds' = [activeRounds EXCEPT ![v] = activeRounds[v] \cup (bestFinalized[v] + 1)..h]
    /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime, fTime, jTime, jVal>>

(**************************************************************************)
(* Validator $v$ receives the justification of height $h$, at least       *)
(* $delta$ after its justification proof was complete. It has voted for   *)
(* every height up to its finalized height already, so it casts no vote,  *)
(* and its active rounds at or below $h$ end.                             *)
(**************************************************************************)
EveryBlockReceiveJustified(v, h) ==
    /\ bestJustified[v] < h
    /\ h <= bestFinalized[v]
    /\ VotesSentBy(h, now - delta)
    /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
    /\ activeRounds' = [activeRounds EXCEPT ![v] = {r \in activeRounds[v] : r > h}]
    /\ UNCHANGED <<now, fin, finTime, bestFinalized, voteTime, fVoteTime, fTime, jTime, jVal>>

(**************************************************************************)
(* The steps of the honest validators: voting on every block.             *)
(**************************************************************************)
EveryBlockHonestNext ==
    \E v \in HonestValidators, h \in Heights :
        \/ EveryBlockReceiveFinalized(v, h)
        \/ EveryBlockReceiveJustified(v, h)

EveryBlockNext == EnvNext \/ EveryBlockHonestNext \/ FaultyNext

EveryBlockSpec == Init /\ [][EveryBlockNext]_vars

(**************************************************************************)
(* The fairness condition of BeefyRT.tla for this model's receive         *)
(* actions.                                                               *)
(**************************************************************************)
EveryBlockFairness ==
    /\ WF_vars(Tick)
    /\ \A v \in HonestValidators, h \in Heights :
           /\ WF_vars(EveryBlockReceiveFinalized(v, h))
           /\ WF_vars(EveryBlockReceiveJustified(v, h))

FairEveryBlockSpec == EveryBlockSpec /\ EveryBlockFairness


=============================================================================
