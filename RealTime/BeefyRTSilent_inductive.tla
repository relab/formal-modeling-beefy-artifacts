-------------------- MODULE BeefyRTSilent_inductive -------------------------
(**************************************************************************)
(* The inductive invariant of the real-time model with silent faulty      *)
(* validators (SilentSpec). It bounds the lag of the justification layer  *)
(* by Alpha, a number computed from delta, Delta, and K below. The lemma  *)
(* BoundsFacts of BeefyRTSilent_proofs.tla proves the arithmetic facts    *)
(* about these numbers that the proof uses.                               *)
(**************************************************************************)
EXTENDS BeefyRTSilent

(**************************************************************************)
(* The maximum of two integers.                                           *)
(**************************************************************************)
Max(a, b) == IF a >= b THEN a ELSE b

(**************************************************************************)
(* The window size: a power of two large enough that no view jumps over   *)
(* the window $(j + Omega, j + 2 Omega]$ and no validator starts above    *)
(* it.                                                                    *)
(**************************************************************************)
Omega == NextPowerOfTwo[Max(Gamma, Max((AlphaStar + Gamma + 2 * MaxFin(Delta) + 1) \div 3,
                                       (MaxFin(2 * Delta) + Gamma + MaxFin(Delta)) \div 2))]

(**************************************************************************)
(* The bound on the lag in SilentSpec, the bound on how far below the     *)
(* receivable heights an honest validator votes, and the bound on how far *)
(* the finalized height of an honest validator lies above a justified     *)
(* height when it takes that height.                                      *)
(**************************************************************************)
Alpha == Max(2 * MaxFin(2 * Delta) + Gamma - 1, AlphaStar + Omega)
Rho == (Alpha + Gamma) \div 2
Eta == Rho + MaxFin(Delta)

(**************************************************************************)
(* The honest validators that voted for $h$ at or before time $t$, and    *)
(* whether they form a quorum. With silent faulty validators, the latter  *)
(* is VotesSentBy(h, t) (lemma SilentVotesSentBy of                       *)
(* BeefyRTSilent_proofs.tla).                                             *)
(**************************************************************************)
HonestVotersBy(h, t) == {u \in HonestValidators : 0 <= voteTime[u][h] /\ voteTime[u][h] <= t}
HonestVotesSentBy(h, t) == HonestVotersBy(h, t) \in Quorums

(**************************************************************************)
(* The faulty validators have voted for genesis, at time 0, and for no    *)
(* other height.                                                          *)
(**************************************************************************)
FaultySilent ==
    \A f \in FaultyValidators : \A h \in Heights : fVoteTime[f][h] = IF h = 0 THEN 0 ELSE -1

(**************************************************************************)
(* Finalization times: genesis at time 0, no height finalized in the      *)
(* future, and consecutive finalizations at least FinPeriod apart.        *)
(**************************************************************************)
FinTimes ==
    /\ finTime[0] = 0
    /\ \A h \in 0..fin : finTime[h] <= now
    /\ \A h \in 0..fin : h + 1 <= fin => finTime[h] + FinPeriod <= finTime[h + 1]

(**************************************************************************)
(* The finalized view of an honest validator: it lies on the finalized    *)
(* chain, and fTime records when each height was reached, at least delta  *)
(* and at most Delta after it was finalized.                              *)
(**************************************************************************)
FinalizedView ==
    \A v \in HonestValidators :
        /\ bestFinalized[v] <= fin
        /\ fTime[v][0] = 0
        /\ \A h \in Heights : fTime[v][h] >= 0 <=> h <= bestFinalized[v]
        /\ \A h \in Heights : fTime[v][h] <= now
        /\ \A h \in 1..bestFinalized[v] :
               /\ finTime[h] + delta <= fTime[v][h]
               /\ fTime[v][h] <= finTime[h] + Delta

(**************************************************************************)
(* Every finalized height whose maximum delay has passed is received.     *)
(**************************************************************************)
FinalizedDeadline ==
    \A v \in HonestValidators : \A h \in 0..fin :
        finTime[h] + Delta < now => h <= bestFinalized[v]

(**************************************************************************)
(* The justified view of an honest validator: jTime records when it       *)
(* reached each height and jVal the height it took then, whose            *)
(* justification proof was complete delta earlier; its current justified  *)
(* height is one it took.                                                 *)
(**************************************************************************)
JustifiedView ==
    \A v \in HonestValidators :
        /\ bestJustified[v] <= bestFinalized[v]
        /\ jTime[v][0] = 0
        /\ jVal[v][0] = 0
        /\ jVal[v][bestJustified[v]] = bestJustified[v]
        /\ \A h \in Heights : jTime[v][h] >= 0 <=> h <= bestJustified[v]
        /\ \A h \in Heights : jTime[v][h] <= now
        /\ \A h \in 1..bestJustified[v] :
               /\ h <= jVal[v][h]
               /\ HonestVotesSentBy(jVal[v][h], jTime[v][h] - delta)

(**************************************************************************)
(* Every height whose justification proof was complete Delta + 1 ago is   *)
(* received.                                                              *)
(**************************************************************************)
JustifiedDeadline ==
    \A v \in HonestValidators : \A h \in Heights :
        HonestVotesSentBy(h, now - Delta - 1) => h <= bestJustified[v]

(**************************************************************************)
(* A validator reaches a justified height at most Delta after its         *)
(* justification proof is complete.                                       *)
(**************************************************************************)
JustifiedTimely ==
    \A v \in HonestValidators : \A h \in 1..bestJustified[v] : \A t \in Int :
        HonestVotesSentBy(h, t) => jTime[v][h] <= t + Delta

(**************************************************************************)
(* Votes are sent in the past, and genesis is voted at time 0.            *)
(**************************************************************************)
VoteTimes ==
    \A v \in HonestValidators :
        /\ voteTime[v][0] = 0
        /\ \A h \in Heights : -1 <= voteTime[v][h] /\ voteTime[v][h] <= now

(**************************************************************************)
(* A vote lies at most Rho below every height that was receivable when it *)
(* was sent.                                                              *)
(**************************************************************************)
VoteLag ==
    \A v \in HonestValidators : \A r \in Heights : \A h \in 0..fin :
        /\ voteTime[v][r] >= 0
        /\ finTime[h] + delta <= voteTime[v][r]
        => h - r <= Rho

(**************************************************************************)
(* Every receivable height lies at most Alpha above the justified height  *)
(* of every honest validator.                                             *)
(**************************************************************************)
Frontier ==
    \A w \in HonestValidators : \A h \in 0..fin :
        finTime[h] + delta <= now => h - bestJustified[w] <= Alpha

(**************************************************************************)
(* The time a validator's justified height left $j$, or -1 if it has not. *)
(**************************************************************************)
LeftTime(v, j) == IF j + 1 <= bestJustified[v] THEN jTime[v][j + 1] ELSE -1

(**************************************************************************)
(* If a validator held the justified height $j$ while its finalized       *)
(* height passed $j + Omega$, it voted for $j + Omega$ by then: no view   *)
(* jumps over the window $(j + Omega, j + 2 Omega]$ of round $j + Omega$, *)
(* and no validator starts above it.                                      *)
(**************************************************************************)
WindowVotes ==
    \A v \in HonestValidators : \A j \in Heights :
        /\ j + Omega + 1 \in Heights
        /\ jTime[v][j] >= 0
        /\ jVal[v][j] = j
        /\ fTime[v][j + Omega + 1] >= 0
        /\ LeftTime(v, j) >= 0
              => Max(jTime[v][j], fTime[v][j + Omega + 1]) < LeftTime(v, j)
        => /\ voteTime[v][j + Omega] >= 0
           /\ voteTime[v][j + Omega] <= Max(jTime[v][j], fTime[v][j + Omega + 1])

IndInv ==
    /\ TypeOK
    /\ FinTimes
    /\ FinalizedView
    /\ FinalizedDeadline
    /\ JustifiedView
    /\ JustifiedDeadline
    /\ JustifiedTimely
    /\ VoteTimes
    /\ VoteLag
    /\ Frontier
    /\ WindowVotes
    /\ FaultySilent

=============================================================================
