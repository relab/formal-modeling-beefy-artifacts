---------------------- MODULE MC_AlphaStarWitness2 --------------------------
(**************************************************************************)
(* A second behavior of the vote-on-every-block model, as in              *)
(* MC_AlphaStarWitness.tla but with delta = 3, Delta = 7, and K = 1, so   *)
(* that consecutive blocks are finalized at least 3 apart. Here           *)
(* AlphaStar = MaxFin(12) = 4 is smaller than MaxFin(2 Delta) = 5, and    *)
(* the lag still reaches AlphaStar, so the bound of                       *)
(* BeefyRTEveryBlock_proofs.tla is exact for these parameters too.        *)
(*                                                                        *)
(* The adversary finalizes heights 1..4 as fast as allowed, at times 3,   *)
(* 6, 9, and 12, so all four lie in the span [t - 2 Delta, t - delta] =   *)
(* [3, 14] for t = 17. It delivers no height to an honest validator       *)
(* before time 10 = t - Delta, the deadline of height 1, so the proof of  *)
(* height 1 is complete at time 10 and need not be accepted before time   *)
(* 17, and it delivers height 4 to v0 at time 17. Then bestFinalized[v0]  *)
(* = 4 while every honest validator still has bestJustified = 0.          *)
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
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "RF", v |-> v0, h |-> 2],
  [a |-> "RF", v |-> v1, h |-> 2],
  [a |-> "RF", v |-> v2, h |-> 2],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Fin", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "RF", v |-> v0, h |-> 3],
  [a |-> "RF", v |-> v1, h |-> 3],
  [a |-> "RF", v |-> v2, h |-> 3],
  [a |-> "Tick", v |-> v0, h |-> 0],
  [a |-> "RF", v |-> v0, h |-> 4]>>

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
(* After the last step, the lag is AlphaStar = 4, so LagBound(3) fails,   *)
(* and AlphaStar is smaller than MaxFin(2 Delta) = 5.                     *)
(**************************************************************************)
LagReached ==
    i > Len(T) =>
        /\ AlphaStar = 4
        /\ MaxFin(2 * Delta) = 5
        /\ now = 17
        /\ bestFinalized[v0] = 4
        /\ bestJustified[v0] = 0 /\ bestJustified[v1] = 0 /\ bestJustified[v2] = 0
        /\ LagBound(AlphaStar)
        /\ ~LagBound(AlphaStar - 1)
=============================================================================
