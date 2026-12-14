-------------------- MODULE MC_BeefySingleRound -----------------------------
(**************************************************************************)
(* TLC harness for the deadlock of the single-round restriction           *)
(* (BeefySingleRound.tla), Example 3.3 of the paper. The honest           *)
(* validators are v0, v1, and v2, the faulty validator is v3, the quorums *)
(* are the sets of at least three of the four validators, and all blocks  *)
(* lie in epoch 0. MC_BeefySingleRound_FaultyVotes.cfg replays steps      *)
(* (i)-(iii) of Example 3.3, in which v0, v1, and v2 vote for b1, b2, and *)
(* b4, as a sequence of steps of SingleRoundSpec, so a step that is not   *)
(* enabled shows up as a deadlock of TLC. It then explores every          *)
(* continuation from the state it reaches, including step (iv) and        *)
(* arbitrary votes of v3; the invariant asserts that no block other than  *)
(* b0 is ever justified.                                                  *)
(**************************************************************************)
EXTENDS BeefySingleRound, Sequences, TLC
CONSTANTS v0, v1, v2, v3, b0, b1, b2, b3, b4, b5, b6

MC_HonestValidators == {v0, v1, v2}
MC_FaultyValidators == {v3}
MC_Quorums == {Q \in SUBSET (MC_HonestValidators \cup MC_FaultyValidators) : Cardinality(Q) >= 3}
MC_Blocks == {b0, b1, b2, b3, b4, b5, b6}
MC_Epochs == {0}
MC_Heights == 0..6

(**************************************************************************)
(* Steps (i)-(iii) of Example 3.3, after the chain b0 <- ... <- b5 is     *)
(* proposed and finalized.                                                *)
(**************************************************************************)
FaultyVotesTrace ==
    <<[a |-> "Propose", v |-> v0, b |-> b1, p |-> b0],
      [a |-> "Finalize", v |-> v0, b |-> b1, p |-> b0],
      [a |-> "Propose", v |-> v0, b |-> b2, p |-> b1],
      [a |-> "Finalize", v |-> v0, b |-> b2, p |-> b0],
      [a |-> "Propose", v |-> v0, b |-> b3, p |-> b2],
      [a |-> "Finalize", v |-> v0, b |-> b3, p |-> b0],
      [a |-> "Propose", v |-> v0, b |-> b4, p |-> b3],
      [a |-> "Finalize", v |-> v0, b |-> b4, p |-> b0],
      [a |-> "Propose", v |-> v0, b |-> b5, p |-> b4],
      [a |-> "Finalize", v |-> v0, b |-> b5, p |-> b0],
      [a |-> "RF", v |-> v0, b |-> b1, p |-> b0],
      [a |-> "Vote", v |-> v0, b |-> b0, p |-> b0],
      [a |-> "RF", v |-> v1, b |-> b3, p |-> b0],
      [a |-> "Vote", v |-> v1, b |-> b0, p |-> b0],
      [a |-> "RF", v |-> v2, b |-> b5, p |-> b0],
      [a |-> "Vote", v |-> v2, b |-> b0, p |-> b0]>>

VARIABLE i

(**************************************************************************)
(* One step of a trace.                                                   *)
(**************************************************************************)
TraceStep(s) ==
    CASE s.a = "Propose"  -> Propose(s.b, s.p, 0)
      [] s.a = "Finalize" -> Finalize(s.b)
      [] s.a = "RF"       -> ReceiveFinalized(s.v, s.b)
      [] s.a = "Vote"     -> SingleRoundCastVote(s.v)

(**************************************************************************)
(* Replay the trace T, then take steps of SingleRoundNext. After the      *)
(* trace, stuttering is allowed, so that TLC, which checks for deadlock,  *)
(* reports a deadlock only if a step of the trace is not enabled.         *)
(**************************************************************************)
ReplayNext(T) ==
    \/ /\ i <= Len(T)
       /\ i' = i + 1
       /\ TraceStep(T[i])
    \/ /\ i > Len(T)
       /\ UNCHANGED i
       /\ SingleRoundNext
    \/ /\ i > Len(T)
       /\ UNCHANGED <<vars, i>>

FaultyVotesSpec == Init /\ i = 1 /\ [][ReplayNext(FaultyVotesTrace)]_<<vars, i>>

(**************************************************************************)
(* The state reached by steps (i)-(iii): b1, b2, and b4 have one honest   *)
(* vote each.                                                             *)
(**************************************************************************)
FaultyVotesReached ==
    i > Len(FaultyVotesTrace) =>
        /\ Voters(b1) \cap MC_HonestValidators = {v0}
        /\ Voters(b2) \cap MC_HonestValidators = {v1}
        /\ Voters(b4) \cap MC_HonestValidators = {v2}

(**************************************************************************)
(* No block other than b0 is ever justified.                              *)
(**************************************************************************)
OnlyGenesisJustified == \A b \in Blocks \ {b0} : ~Justified(b)

=============================================================================
