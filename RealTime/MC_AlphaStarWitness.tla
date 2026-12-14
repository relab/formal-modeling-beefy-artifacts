----------------------- MODULE MC_AlphaStarWitness --------------------------
(**************************************************************************)
(* A behavior of the vote-on-every-block model, with three honest         *)
(* validators, one faulty validator that does not vote, the quorums the   *)
(* sets of at least three of the four validators, delta = 1, Delta = 3,   *)
(* and K = 1, in which the lag reaches AlphaStar = 6, so the bound of     *)
(* BeefyRTEveryBlock_proofs.tla is exact for these parameters. TLC        *)
(* replays the behavior step by step: each step must be a step of the     *)
(* given action of Next, so a step that is not enabled shows up as a      *)
(* deadlock, and LagReached checks the final state.                       *)
(**************************************************************************)
EXTENDS BeefyRTEveryBlock, Sequences, TLC
CONSTANTS v0, v1, v2, v3

MC_HonestValidators == {v0, v1, v2}
MC_FaultyValidators == {v3}
MC_Quorums == {Q \in SUBSET (MC_HonestValidators \cup MC_FaultyValidators) : Cardinality(Q) >= 3}
MC_Heights == 0..10

(**************************************************************************)
(* The behavior: one action per step.                                     *)
(**************************************************************************)
T == <<[a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "RF", v |-> v0, h |-> 3],
  [a |-> "RF", v |-> v1, h |-> 3],
  [a |-> "RF", v |-> v2, h |-> 3],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "RF", v |-> v0, h |-> 6]>>

VARIABLE i

TraceInit == Init /\ i = 1

TraceNext ==
    \/ /\ i <= Len(T)
       /\ i' = i + 1
       /\ LET s == T[i]
          IN  CASE s.a = "Tick" -> Tick
                [] s.a = "Fin"  -> Finalize
                [] s.a = "RF"   -> EveryBlockReceiveFinalized(s.v, s.h)
                [] s.a = "RJ"   -> EveryBlockReceiveJustified(s.v, s.h)
    \/ /\ i > Len(T)
       /\ UNCHANGED <<vars, i>>

TraceSpec == TraceInit /\ [][TraceNext]_<<vars, i>>

(**************************************************************************)
(* After the last step, the lag is AlphaStar = 6, so LagBound(5) fails.   *)
(**************************************************************************)
LagReached ==
    i > Len(T) =>
        /\ AlphaStar = 6
        /\ now = 7
        /\ bestFinalized[v0] = 6
        /\ bestJustified[v0] = 0 /\ bestJustified[v1] = 0 /\ bestJustified[v2] = 0
        /\ LagBound(AlphaStar)
        /\ ~LagBound(AlphaStar - 1)
=============================================================================
