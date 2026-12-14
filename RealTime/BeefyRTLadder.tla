--------------------------- MODULE BeefyRTLadder ----------------------------
(**************************************************************************)
(* A strategy of the environment and the faulty validator in the          *)
(* real-time model with faulty votes (Spec of BeefyRT.tla) under which    *)
(* the lag of the justification layer grows without bound. The model      *)
(* parameters are fixed: three honest validators $v0$, $v1$, and $v2$,    *)
(* one faulty validator $v3$, the quorums the sets of at least three of   *)
(* the four, delta = 1, Delta = 3, and K = 1.                             *)
(*                                                                        *)
(* Every step of the strategy is a step of Next, so every behavior of     *)
(* LadderSpec is a behavior of Spec. The strategy only fixes which step   *)
(* is taken next: it adds the variables $pc$ to $iter$ below, which       *)
(* record where it is, and which no action of BeefyRT.tla reads.          *)
(*                                                                        *)
(* Height $h$ is finalized at time $h$. After a prefix of 33 steps, which *)
(* ends at time 8, the strategy repeats an iteration for each height      *)
(* $rec = 3, 4, \ldots$, whose justification proof is complete when the   *)
(* iteration starts:                                                      *)
(*  - the validator among $v1$ and $v2$ of the parity of $rec$, and then  *)
(*    $v0$, receive the justification of $rec$;                           *)
(*  - $v2$, $v1$, and $v0$ receive the newest receivable height, and, in  *)
(*    an iteration of two time units, time advances and they do so again; *)
(*  - $v3$ votes for $rec + 1$, which completes its justification proof,  *)
(*    and time advances.                                                  *)
(* So $v0$ holds every justified height, $v2$ only the even and $v1$ only *)
(* the odd ones. In the iterations, every vote is cast with a gap of at   *)
(* least 3, for which the jump is even, so $v2$ votes in no odd and $v1$  *)
(* in no even round above 2: no height above 2 has the votes of all three *)
(* honest validators, and no justification proof above 2 is complete      *)
(* before $v3$ votes.                                                     *)
(*                                                                        *)
(* An iteration takes two time units, in which two heights are finalized  *)
(* and one is justified, so the gap of $v0$ grows by one per iteration.   *)
(* While that gap is in $(win, 2 win]$, $v0$ votes in round $j + win$     *)
(* from every height $j$ it holds, so the heights it has voted for are    *)
(* consecutive. Once the gap passes $2 win$ ($hold$ becomes true, at the  *)
(* height $hs$), the following $win - 2$ iterations take one time unit,   *)
(* which keeps the gap at $2 win$ when $v0$ receives a justification and  *)
(* at $2 win + 1$ after it receives the next finalized height: from each  *)
(* of these heights $j$, $v0$ votes both in round $j + win$ and in round  *)
(* $j + 2 win$. After $win$ such heights, the rounds $j + 2 win$ continue *)
(* the rounds $j + win$ without a gap, and $win$ doubles.                 *)
(**************************************************************************)
EXTENDS BeefyRT

CONSTANTS
    \* The honest validators.
    v0, v1, v2,
    \* The faulty validator.
    v3

(**************************************************************************)
(* The model parameters of the strategy. They satisfy the assumptions of  *)
(* BeefyRT.tla (theorem ParametersOK of BeefyRTLadder_proofs.tla).        *)
(**************************************************************************)
ASSUMPTION LadderParameters ==
    /\ v0 /= v2 /\ v0 /= v1 /\ v2 /= v1
    /\ v3 /= v0 /\ v3 /= v2 /\ v3 /= v1
    /\ HonestValidators = {v0, v1, v2}
    /\ FaultyValidators = {v3}
    /\ Quorums = {{v0, v1, v2}, {v0, v1, v3}, {v0, v2, v3}, {v1, v2, v3}, {v0, v1, v2, v3}}
    /\ delta = 1
    /\ Delta = 3
    /\ K = 1

VARIABLES
    \* The next step of the strategy.
    pc,
    \* The number of steps of the prefix taken so far.
    pre,
    \* Whether the current iteration is in its second time unit.
    sec,
    \* The height whose justification the current iteration hands out.
    rec,
    \* The jump of v0 before its gap passes 2 * win; a power of two.
    win,
    \* Whether the gap of v0 has passed 2 * win, and the height at which.
    hold, hs,
    \* The number of iterations completed.
    iter

(**************************************************************************)
(* Tuple of all variables of the strategy.                                *)
(**************************************************************************)
lvars == <<vars, pc, pre, sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* The validator among $v2$ and $v1$ that takes the justified height $h$, *)
(* and the other one: $v2$ takes the even and $v1$ the odd heights.       *)
(**************************************************************************)
Dec(h) == IF h % 2 = 0 THEN v2 ELSE v1
Oth(h) == IF h % 2 = 0 THEN v1 ELSE v2

LInit ==
    /\ Init
    /\ pc = "pre"
    /\ pre = 0
    /\ sec = FALSE
    /\ rec = 3
    /\ win = 2
    /\ hold = FALSE
    /\ hs = 0
    /\ iter = 0

(**************************************************************************)
(* Step $k$ of the prefix. Heights 1 to 7 are finalized at times 1 to 7.  *)
(* At time 4, $v0$ votes in rounds 1 and 2, $v2$ in round 2, and $v1$ in  *)
(* round 1, and $v3$ completes the justification proof of 1. At time 5,   *)
(* $v1$ votes in round 2, whose proof is thereby complete, and then takes *)
(* 1, and $v0$ takes 1; at time 6, $v2$ and $v0$ take 2. Both $v0$ and    *)
(* $v1$ then vote in round 3, and both $v0$ and $v2$ in round 4. At time  *)
(* 7, $v3$ completes the justification proof of 3.                        *)
(**************************************************************************)
PrefixStep(k) ==
    \/ k \in {0, 2, 4, 6, 13, 19, 26, 32} /\ Tick
    \/ k \in {1, 3, 5, 12, 18, 25, 31} /\ Finalize
    \/ k = 7 /\ ReceiveFinalized(v0, 2)
    \/ k = 8 /\ ReceiveFinalized(v0, 3)
    \/ k = 9 /\ ReceiveFinalized(v2, 3)
    \/ k = 10 /\ ReceiveFinalized(v1, 2)
    \/ k = 11 /\ FaultyVote(v3, 1)
    \/ k = 14 /\ ReceiveFinalized(v1, 4)
    \/ k = 15 /\ ReceiveJustified(v1, 1)
    \/ k = 16 /\ ReceiveJustified(v0, 1)
    \/ k = 17 /\ ReceiveFinalized(v0, 4)
    \/ k = 20 /\ ReceiveFinalized(v2, 5)
    \/ k = 21 /\ ReceiveJustified(v2, 2)
    \/ k = 22 /\ ReceiveJustified(v0, 2)
    \/ k = 23 /\ ReceiveFinalized(v0, 5)
    \/ k = 24 /\ ReceiveFinalized(v1, 5)
    \/ k = 27 /\ ReceiveFinalized(v2, 6)
    \/ k = 28 /\ ReceiveFinalized(v1, 6)
    \/ k = 29 /\ ReceiveFinalized(v0, 6)
    \/ k = 30 /\ FaultyVote(v3, 3)

(**************************************************************************)
(* The prefix: 33 steps, after which the iterations start.                *)
(**************************************************************************)
Prefix ==
    /\ pc = "pre"
    /\ pre \in 0..32
    /\ PrefixStep(pre)
    /\ pre' = pre + 1
    /\ pc' = IF pre = 32 THEN "rjd" ELSE "pre"
    /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* An iteration takes two time units, unless $hold$ is true and fewer     *)
(* than $win - 1$ heights above $hs$ have been handed out; it is in its   *)
(* last time unit if it takes one time unit or is in its second.          *)
(**************************************************************************)
Two == ~hold \/ rec - hs = win - 1
Last == sec \/ ~Two

(**************************************************************************)
(* The validator of the parity of $rec$ receives the justification of     *)
(* $rec$.                                                                 *)
(**************************************************************************)
TakeDec ==
    /\ pc = "rjd"
    /\ ReceiveJustified(Dec(rec), rec)
    /\ pc' = "rj0"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* $v0$ receives the justification of $rec$.                              *)
(**************************************************************************)
TakeV0 ==
    /\ pc = "rj0"
    /\ ReceiveJustified(v0, rec)
    /\ pc' = "rf2"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* $v2$, then $v1$, then $v0$ receive the newest receivable height. After *)
(* $v0$, the faulty validator votes if this is the last time unit of the  *)
(* iteration.                                                             *)
(**************************************************************************)
RecvV2 ==
    /\ pc = "rf2"
    /\ ReceiveFinalized(v2, now - 1)
    /\ pc' = "rf1"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

RecvV1 ==
    /\ pc = "rf1"
    /\ ReceiveFinalized(v1, now - 1)
    /\ pc' = "rf0"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

RecvV0 ==
    /\ pc = "rf0"
    /\ ReceiveFinalized(v0, now - 1)
    /\ pc' = IF Last THEN "fv" ELSE "fin"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* The faulty validator votes for $rec + 1$, which completes its          *)
(* justification proof.                                                   *)
(**************************************************************************)
Complete ==
    /\ pc = "fv"
    /\ FaultyVote(v3, rec + 1)
    /\ pc' = "fin"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* The next height is finalized.                                          *)
(**************************************************************************)
FinalizeNext ==
    /\ pc = "fin"
    /\ Finalize
    /\ pc' = "tick"
    /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>

(**************************************************************************)
(* Time advances to the second time unit of the iteration.                *)
(**************************************************************************)
SecondUnit ==
    /\ pc = "tick"
    /\ ~Last
    /\ Tick
    /\ pc' = "rf2"
    /\ sec' = TRUE
    /\ UNCHANGED <<pre, rec, win, hold, hs, iter>>

(**************************************************************************)
(* Time advances and the next iteration starts. If the gap of $v0$ has    *)
(* just passed $2 win$, $hold$ becomes true; and once $win - 1$ heights   *)
(* above $hs$ have been handed out since, $win$ doubles and $hold$        *)
(* becomes false.                                                         *)
(**************************************************************************)
NextIteration ==
    /\ pc = "tick"
    /\ Last
    /\ Tick
    /\ pc' = "rjd"
    /\ sec' = FALSE
    /\ rec' = rec + 1
    /\ iter' = iter + 1
    /\ hold' = IF hold
               THEN rec - hs /= win - 1
               ELSE bestFinalized[v0] - bestJustified[v0] = 2 * win + 1
    /\ hs' = IF hold THEN hs ELSE rec
    /\ win' = IF hold /\ rec - hs = win - 1 THEN 2 * win ELSE win
    /\ pre' = pre

(**************************************************************************)
(* The steps of an iteration.                                             *)
(**************************************************************************)
Iteration ==
    \/ TakeDec
    \/ TakeV0
    \/ RecvV2
    \/ RecvV1
    \/ RecvV0
    \/ Complete
    \/ FinalizeNext
    \/ SecondUnit
    \/ NextIteration

LNext == Prefix \/ Iteration

LadderSpec == LInit /\ [][LNext]_lvars

(**************************************************************************)
(* The fairness condition: the strategy keeps taking steps.               *)
(**************************************************************************)
LadderFairness == WF_lvars(LNext)

FairLadderSpec == LadderSpec /\ LadderFairness

=============================================================================
