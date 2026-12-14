------------------------- MODULE BeefyRTTime_proofs ------------------------
(**************************************************************************)
(* TLAPS proofs that time advances in the three real-time models, under   *)
(* their fairness conditions (FairSpec, FairSilentSpec, and               *)
(* FairEveryBlockSpec): from time 0, the clock reaches every time         *)
(* (TimeAdvances of BeefyRT.tla).                                         *)
(*                                                                        *)
(* While time stands still, no step makes a message overdue, so the       *)
(* number of overdue messages does not grow (OverdueShrinks). Weak        *)
(* fairness of the receive action of an overdue message makes the number  *)
(* drop, and when it is zero, weak fairness of Tick advances time (WF1:   *)
(* ProgressF, ProgressJ, ProgressTick). Induction on the number of        *)
(* overdue messages and on the time gives TimeAdvances. The silent model  *)
(* has fewer behaviors than the model with faulty votes, and voting on    *)
(* every block repeats the proof with its own receive actions.            *)
(**************************************************************************)
EXTENDS BeefyRT_proofs, BeefyRTSilent, BeefyRTEveryBlock, FiniteSetTheorems

(**************************************************************************)
(* Time advances                                                          *)
(**************************************************************************)

(**************************************************************************)
(* The defining equation of the recursive function NextPowerOfTwo.        *)
(**************************************************************************)
LEMMA NextPowerOfTwoDef ==
    NextPowerOfTwo = [n \in Nat |-> IF n <= 1 THEN 1 ELSE 2 * NextPowerOfTwo[(n + 1) \div 2]]
<1> DEFINE Def(g, n) == IF n <= 1 THEN 1 ELSE 2 * g[(n + 1) \div 2]
           ff[n \in Nat] == Def(ff, n)
<1>1. ASSUME NEW n \in Nat, NEW g, NEW h, \A i \in 0 .. (n - 1) : g[i] = h[i]
      PROVE  Def(g, n) = Def(h, n)
    BY <1>1
<1> HIDE DEF Def
<1>2. ff = [n \in Nat |-> Def(ff, n)]
    BY <1>1, RecursiveFcnOfNat, Isa
<1> USE DEF Def
<1>3. ff = NextPowerOfTwo
    BY Zenon DEF NextPowerOfTwo
<1> HIDE DEF ff
<1> QED BY <1>2, <1>3

(**************************************************************************)
(* Bounds on NextPowerOfTwo: $x \leq p(x) \leq 2x - 1$ for $x \geq 1$,    *)
(* and $p(x) \leq 2x - 2$ for $x \geq 2$, since $p(x)$ is even then.      *)
(**************************************************************************)
LEMMA NextPowerOfTwoBounds ==
\A x \in Nat :
    /\ NextPowerOfTwo[x] \in Nat
    /\ NextPowerOfTwo[x] >= x
    /\ NextPowerOfTwo[x] >= 1
    /\ x >= 1 => NextPowerOfTwo[x] <= 2 * x - 1
    /\ x >= 2 => NextPowerOfTwo[x] <= 2 * x - 2
<1> DEFINE P(n) == /\ NextPowerOfTwo[n] \in Nat
                   /\ NextPowerOfTwo[n] >= n
                   /\ NextPowerOfTwo[n] >= 1
                   /\ n >= 1 => NextPowerOfTwo[n] <= 2 * n - 1
                   /\ n >= 2 => NextPowerOfTwo[n] <= 2 * n - 2
<1>1. ASSUME NEW n \in Nat, \A m \in 0 .. (n - 1) : P(m)
      PROVE  P(n)
    BY <1>1, NextPowerOfTwoDef
<1>2. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

(**************************************************************************)
(* The jump of the round selection for a gap $g \geq 1$ is between 1 and  *)
(* $g$, so a validator votes at most at its finalized height.             *)
(**************************************************************************)
LEMMA JumpBounds ==
ASSUME NEW g \in Nat, g >= 1
PROVE  Jump(g) \in Nat /\ 1 <= Jump(g) /\ Jump(g) <= g
BY NextPowerOfTwoBounds DEF Jump

(**************************************************************************)
(* An honest vote for a height above genesis is for a finalized height,   *)
(* cast at least $delta$ after that height was finalized.                 *)
(**************************************************************************)
HonestVotes ==
    \A u \in HonestValidators : \A x \in Heights :
        voteTime[u][x] >= 0 /\ x >= 1 => x <= fin /\ finTime[x] + delta <= voteTime[u][x]

(**************************************************************************)
(* castVote, from a finalized height $f$ that is receivable if the        *)
(* validator votes, preserves HonestVotes: the round is at most $f$.      *)
(**************************************************************************)
LEMMA CastVoteHonest ==
ASSUME RecvTypes, FinTimes, HonestVotes, NEW v \in HonestValidators, NEW j \in Nat, NEW f \in Nat,
       NEW rounds, castVote(v, j, f, rounds), f <= fin, j < f => finTime[f] + delta <= now,
       fin' = fin, finTime' = finTime
PROVE  HonestVotes'
<1> USE DEF Heights
<1>0. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat] /\ delta \in Nat
      /\ voteTime \in [HonestValidators -> [Nat -> Int]]
    BY ConstantFacts DEF RecvTypes
<1> SUFFICES ASSUME NEW u \in HonestValidators, NEW x \in Nat, voteTime'[u][x] >= 0, x >= 1
             PROVE  x <= fin /\ finTime[x] + delta <= voteTime'[u][x]
    BY DEF HonestVotes
<1>1. CASE j < f
    <2> DEFINE r == Round(j, f)
    <2>1. r \in Nat /\ r <= f
        <3>1. Jump(f - j) \in Nat /\ Jump(f - j) <= f - j
            BY <1>1, JumpBounds
        <3> QED BY <3>1 DEF Round
    <2>2. finTime[r] + delta <= now
        <3>1. finTime[r] + FinPeriod * 0 <= finTime[f]
            BY <2>1, SpacingAtLeast
        <3> QED BY <3>1, <1>1, <1>0, <2>1, ConstantFacts
    <2>3. \/ voteTime' = voteTime
          \/ voteTime' = [voteTime EXCEPT ![v][r] = now]
        BY <1>1 DEF castVote
    <2> HIDE DEF r
    <2>4. CASE voteTime'[u][x] = voteTime[u][x]
        BY <2>4 DEF HonestVotes
    <2>5. CASE voteTime'[u][x] /= voteTime[u][x]
        <3>1. u = v /\ x = r /\ voteTime'[u][x] = now
            BY <2>1, <2>3, <2>5, <1>0
        <3> QED BY <3>1, <2>1, <2>2, <1>0
    <2> QED BY <2>4, <2>5
<1>2. CASE ~(j < f)
    <2>1. voteTime' = voteTime
        BY <1>2 DEF castVote
    <2> QED BY <2>1 DEF HonestVotes
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* The invariant of the liveness proof, in all three models: the types,   *)
(* the finalization times, the finalized views, and HonestVotes.          *)
(**************************************************************************)
TimeInv == RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes

LEMMA InitTime == Init => TimeInv
<1> SUFFICES ASSUME Init
             PROVE  TimeInv
    OBVIOUS
<1> USE DEF Init, Heights
<1>1. RecvTypes
    BY DEF RecvTypes
<1>2. FinTimes
    BY DEF FinTimes
<1>3. FinalizedViews
    BY DEF FinalizedViews
<1>4. HonestVotes
    BY DEF HonestVotes
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA FinalizeTime ==
ASSUME TimeInv, Finalize
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>g. finTime[fin] + FinPeriod <= now
    BY DEF Finalize
<1>u. /\ fin' = fin + 1 /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
      /\ now' = now /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime /\ fVoteTime' = fVoteTime
    BY DEF Finalize
<1>ty. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat] /\ bestFinalized \in [HonestValidators -> Nat]
       /\ voteTime \in [HonestValidators -> [Nat -> Int]]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>ty DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>ty, <1>u, <1>g DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u, <1>ty DEF FinalizedViews
<1>4. HonestVotes'
    BY <1>i, <1>u, <1>ty DEF HonestVotes
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA TickTime ==
ASSUME TimeInv, Tick
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>u. /\ now' = now + 1 /\ fin' = fin /\ finTime' = finTime /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime /\ fVoteTime' = fVoteTime
    BY DEF Tick
<1>ty. now \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u, <1>ty DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u, <1>ty, ConstantFacts DEF FinalizedViews, RecvTypes
<1>4. HonestVotes'
    BY <1>i, <1>u DEF HonestVotes
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA FaultyVoteTime ==
ASSUME TimeInv, NEW f \in FaultyValidators, NEW h \in Heights, FaultyVote(f, h)
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>u. /\ fVoteTime' = [fVoteTime EXCEPT ![f][h] = now]
      /\ now' = now /\ fin' = fin /\ finTime' = finTime /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime
    BY DEF FaultyVote
<1>ty. now \in Nat /\ fVoteTime \in [FaultyValidators -> [Nat -> Int]]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>ty DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u DEF FinalizedViews
<1>4. HonestVotes'
    BY <1>i, <1>u DEF HonestVotes
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA StutterTime ==
ASSUME TimeInv, UNCHANGED vars
PROVE  TimeInv'
BY DEF vars, TimeInv, RecvTypes, FinTimes, FinalizedViews, HonestVotes

LEMMA ReceiveFinalizedTime ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, ReceiveFinalized(v, h)
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>g. bestFinalized[v] < h /\ h <= fin /\ finTime[h] + delta <= now
    BY DEF ReceiveFinalized
<1>u. /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
      /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestJustified' = bestJustified /\ fVoteTime' = fVoteTime
    BY DEF ReceiveFinalized
<1>c. castVote(v, bestJustified[v], h, activeRounds[v])
    BY DEF ReceiveFinalized
<1>cv. voteTime' \in [HonestValidators -> [Heights -> Int]]
    BY <1>i, <1>c, CastVoteFacts
<1>ty. bestFinalized \in [HonestValidators -> Nat] /\ bestJustified \in [HonestValidators -> Nat]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>cv DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>g, <1>u, <1>ty DEF FinalizedViews
<1>4. HonestVotes'
    BY <1>i, <1>g, <1>u, <1>c, <1>ty, CastVoteHonest
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA ReceiveJustifiedTime ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, ReceiveJustified(v, h)
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>g. bestJustified[v] < h
    BY DEF ReceiveJustified
<1>u. /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
      /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestFinalized' = bestFinalized /\ fVoteTime' = fVoteTime
    BY DEF ReceiveJustified
<1>c. castVote(v, h, bestFinalized[v], {r \in activeRounds[v] : r > h})
    BY DEF ReceiveJustified
<1>cv. voteTime' \in [HonestValidators -> [Heights -> Int]]
    BY <1>i, <1>c, CastVoteFacts
<1>ty. bestFinalized \in [HonestValidators -> Nat] /\ bestJustified \in [HonestValidators -> Nat] /\ now \in Nat
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>cv DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u DEF FinalizedViews
<1>4. HonestVotes'
    <2>1. bestFinalized[v] <= fin /\ (h < bestFinalized[v] => finTime[bestFinalized[v]] + delta <= now)
        BY <1>i, <1>ty DEF FinalizedViews
    <2> QED BY <1>i, <1>u, <1>c, <1>ty, <2>1, CastVoteHonest
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA EveryBlockReceiveFinalizedTime ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, EveryBlockReceiveFinalized(v, h)
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>g. bestFinalized[v] < h /\ h <= fin /\ finTime[h] + delta <= now
    BY DEF EveryBlockReceiveFinalized
<1>u. /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
      /\ voteTime' = [voteTime EXCEPT ![v] =
                       [x \in Heights |-> IF bestFinalized[v] < x /\ x <= h THEN now ELSE voteTime[v][x]]]
      /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestJustified' = bestJustified /\ fVoteTime' = fVoteTime
    BY DEF EveryBlockReceiveFinalized
<1>ty. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat] /\ delta \in Nat
       /\ bestFinalized \in [HonestValidators -> Nat] /\ voteTime \in [HonestValidators -> [Nat -> Int]]
    BY <1>i, ConstantFacts DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>ty DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>g, <1>u, <1>ty DEF FinalizedViews
<1>4. HonestVotes'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW x \in Nat, voteTime'[u][x] >= 0, x >= 1
                 PROVE  x <= fin /\ finTime[x] + delta <= voteTime'[u][x]
        BY <1>u DEF HonestVotes
    <2>1. CASE u = v /\ bestFinalized[v] < x /\ x <= h
        <3>1. voteTime'[u][x] = now
            BY <2>1, <1>u, <1>ty
        <3>2. finTime[x] + FinPeriod * 0 <= finTime[h]
            BY <2>1, <1>g, <1>i, SpacingAtLeast
        <3> QED BY <3>1, <3>2, <2>1, <1>g, <1>ty, ConstantFacts
    <2>2. CASE ~(u = v /\ bestFinalized[v] < x /\ x <= h)
        <3>1. voteTime'[u][x] = voteTime[u][x]
            BY <2>2, <1>u, <1>ty
        <3> QED BY <3>1, <1>i DEF HonestVotes
    <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF TimeInv

LEMMA EveryBlockReceiveJustifiedTime ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, EveryBlockReceiveJustified(v, h)
PROVE  TimeInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ HonestVotes
    BY DEF TimeInv
<1>u. /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
      /\ UNCHANGED <<now, fin, finTime, bestFinalized, voteTime, fVoteTime>>
    BY DEF EveryBlockReceiveJustified
<1>ty. bestJustified \in [HonestValidators -> Nat]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>ty DEF RecvTypes
<1>2. FinTimes' /\ FinalizedViews' /\ HonestVotes'
    BY <1>i, <1>u DEF FinTimes, FinalizedViews, HonestVotes
<1> QED BY <1>1, <1>2 DEF TimeInv

THEOREM TimeInvStep == TimeInv /\ [Next]_vars => TimeInv'
<1> SUFFICES ASSUME TimeInv, [Next]_vars
             PROVE  TimeInv'
    OBVIOUS
<1>1. CASE Finalize
    BY <1>1, FinalizeTime
<1>2. CASE Tick
    BY <1>2, TickTime
<1>3. CASE \E v \in HonestValidators, h \in Heights : ReceiveFinalized(v, h)
    BY <1>3, ReceiveFinalizedTime
<1>4. CASE \E v \in HonestValidators, h \in Heights : ReceiveJustified(v, h)
    BY <1>4, ReceiveJustifiedTime
<1>5. CASE \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
    BY <1>5, FaultyVoteTime
<1>6. CASE UNCHANGED vars
    BY <1>6, StutterTime
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF Next, EnvNext, HonestNext, FaultyNext

THEOREM EBTimeInvStep == TimeInv /\ [EveryBlockNext]_vars => TimeInv'
<1> SUFFICES ASSUME TimeInv, [EveryBlockNext]_vars
             PROVE  TimeInv'
    OBVIOUS
<1>1. CASE Finalize
    BY <1>1, FinalizeTime
<1>2. CASE Tick
    BY <1>2, TickTime
<1>3. CASE \E v \in HonestValidators, h \in Heights : EveryBlockReceiveFinalized(v, h)
    BY <1>3, EveryBlockReceiveFinalizedTime
<1>4. CASE \E v \in HonestValidators, h \in Heights : EveryBlockReceiveJustified(v, h)
    BY <1>4, EveryBlockReceiveJustifiedTime
<1>5. CASE \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
    BY <1>5, FaultyVoteTime
<1>6. CASE UNCHANGED vars
    BY <1>6, StutterTime
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF EveryBlockNext, EnvNext, EveryBlockHonestNext, FaultyNext

THEOREM TimeInvTheorem == Spec => []TimeInv
BY InitTime, TimeInvStep, PTL DEF Spec

THEOREM EBTimeInvTheorem == EveryBlockSpec => []TimeInv
BY InitTime, EBTimeInvStep, PTL DEF EveryBlockSpec

(**************************************************************************)
(* A height above genesis whose justification proof is complete by time   *)
(* $t$ is finalized, at least $delta$ before $t$: the quorum contains an  *)
(* honest validator, which voted for it by $t$.                           *)
(**************************************************************************)
LEMMA JustifiedReceivable ==
ASSUME TimeInv, NEW h \in Heights, h >= 1, NEW t \in Int, VotesSentBy(h, t)
PROVE  h <= fin /\ finTime[h] + delta <= t
<1>0. finTime[h] \in Nat /\ delta \in Nat
    BY ConstantFacts DEF TimeInv, RecvTypes, Heights
<1>1. PICK u \in HonestValidators : u \in VotersBy(h, t)
    BY QuorumAssumption DEF VotesSentBy
<1>2. voteTime[u][h] \in Int /\ 0 <= voteTime[u][h] /\ voteTime[u][h] <= t
    BY <1>1, DisjointValidators DEF VotersBy, TimeInv, RecvTypes, Heights
<1>3. h <= fin /\ finTime[h] + delta <= voteTime[u][h]
    BY <1>2 DEF TimeInv, HonestVotes
<1> QED BY <1>0, <1>2, <1>3

(**************************************************************************)
(* The overdue messages: an honest validator and a finalized height whose *)
(* block, or whose justification proof, has been receivable for at least  *)
(* $Delta$, but the validator has not received it, or a higher one. Tick  *)
(* is enabled iff there are none.                                         *)
(**************************************************************************)
OverdueF ==
    {p \in HonestValidators \X (0..fin) : finTime[p[2]] + Delta <= now /\ bestFinalized[p[1]] < p[2]}

OverdueJ ==
    {p \in HonestValidators \X (0..fin) : VotesSentBy(p[2], now - Delta) /\ bestJustified[p[1]] < p[2]}

Overdue == Cardinality(OverdueF) + Cardinality(OverdueJ)

LEMMA OverdueFacts ==
ASSUME TimeInv
PROVE  IsFiniteSet(OverdueF) /\ IsFiniteSet(OverdueJ) /\ Overdue \in Nat
<1>0. fin \in Nat
    BY DEF TimeInv, RecvTypes, Heights
<1>1. IsFiniteSet(0..fin)
    BY <1>0, FS_Interval
<1>2. IsFiniteSet(HonestValidators \X (0..fin))
    BY <1>1, ConstantsAssumption, FS_Product
<1>3. OverdueF \subseteq HonestValidators \X (0..fin) /\ OverdueJ \subseteq HonestValidators \X (0..fin)
    BY DEF OverdueF, OverdueJ
<1>4. IsFiniteSet(OverdueF) /\ IsFiniteSet(OverdueJ)
    BY <1>2, <1>3, FS_Subset
<1> QED BY <1>4, FS_CardinalityType DEF Overdue

(**************************************************************************)
(* A step that keeps the clock finalizes only now, casts votes only now,  *)
(* and lowers no view. OverdueMono uses this as its hypothesis; as one    *)
(* definition, a caller proves it once and applies the lemma without      *)
(* matching each quantified conjunct.                                     *)
(**************************************************************************)
OverdueMonoHyp ==
    /\ fin' \in Nat /\ fin <= fin'
    /\ \A x \in Heights : x <= fin' /\ finTime'[x] + Delta <= now => x <= fin /\ finTime'[x] = finTime[x]
    /\ \A u \in HonestValidators : \A x \in Heights : voteTime'[u][x] = voteTime[u][x] \/ voteTime'[u][x] = now
    /\ \A u \in FaultyValidators : \A x \in Heights : fVoteTime'[u][x] = fVoteTime[u][x] \/ fVoteTime'[u][x] = now
    /\ bestFinalized' \in [HonestValidators -> Heights] /\ bestJustified' \in [HonestValidators -> Heights]
    /\ \A u \in HonestValidators : bestFinalized[u] <= bestFinalized'[u] /\ bestJustified[u] <= bestJustified'[u]

(**************************************************************************)
(* Such a step makes no message overdue.                                  *)
(**************************************************************************)
LEMMA OverdueMono ==
ASSUME TimeInv, now' = now, OverdueMonoHyp
PROVE  OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
<1> USE DEF Heights, OverdueMonoHyp
<1>0. /\ now \in Nat /\ fin \in Nat /\ Delta \in Nat /\ Delta >= 1 /\ RecvTypes
    BY ConstantFacts DEF TimeInv, RecvTypes
<1>1. OverdueF' \subseteq OverdueF
    <2> SUFFICES ASSUME NEW p \in OverdueF'
                 PROVE  p \in OverdueF
        OBVIOUS
    <2>1. /\ p \in HonestValidators \X (0..fin') /\ finTime'[p[2]] + Delta <= now
          /\ bestFinalized'[p[1]] < p[2]
        BY DEF OverdueF
    <2>2. p[2] <= fin /\ finTime'[p[2]] = finTime[p[2]]
        BY <2>1
    <2>c. /\ p = <<p[1], p[2]>> /\ p[1] \in HonestValidators /\ p[2] \in Nat
          /\ bestFinalized[p[1]] \in Nat /\ bestFinalized'[p[1]] \in Nat
        BY <2>1, <1>0 DEF RecvTypes
    <2>d. p \in HonestValidators \X (0..fin) /\ bestFinalized[p[1]] < p[2]
        BY <2>1, <2>2, <2>c
    <2> QED BY <2>1, <2>2, <2>d DEF OverdueF
<1>2. OverdueJ' \subseteq OverdueJ
    <2> SUFFICES ASSUME NEW p \in OverdueJ'
                 PROVE  p \in OverdueJ
        OBVIOUS
    <2>1. /\ p \in HonestValidators \X (0..fin') /\ VotesSentBy(p[2], now - Delta)'
          /\ bestJustified'[p[1]] < p[2]
        BY DEF OverdueJ
    <2>2. VotersBy(p[2], now - Delta)' \subseteq VotersBy(p[2], now - Delta)
        <3> SUFFICES ASSUME NEW u \in VotersBy(p[2], now - Delta)'
                     PROVE  u \in VotersBy(p[2], now - Delta)
            OBVIOUS
        <3>1. p[2] \in Heights
            BY <2>1
        <3>2. CASE u \in HonestValidators /\ 0 <= voteTime'[u][p[2]] /\ voteTime'[u][p[2]] <= now - Delta
            <4>1. voteTime'[u][p[2]] = voteTime[u][p[2]]
                BY <1>0, <3>1, <3>2
            <4> QED BY <3>2, <4>1 DEF VotersBy
        <3>3. CASE u \in FaultyValidators /\ 0 <= fVoteTime'[u][p[2]] /\ fVoteTime'[u][p[2]] <= now - Delta
            <4>1. fVoteTime'[u][p[2]] = fVoteTime[u][p[2]]
                BY <1>0, <3>1, <3>3
            <4> QED BY <3>3, <4>1 DEF VotersBy
        <3> QED BY <3>2, <3>3 DEF VotersBy
    <2>a. VotersBy(p[2], now - Delta)' \in Quorums
        BY <2>1 DEF VotesSentBy
    <2>b. VotersBy(p[2], now - Delta) \in SUBSET Validators
        BY DEF VotersBy, Validators
    <2>3. VotesSentBy(p[2], now - Delta)
        BY <2>2, <2>a, <2>b, QuorumAssumption DEF VotesSentBy
    <2>4. p[2] \in Nat /\ p[2] >= 1 /\ now - Delta \in Int
        BY <2>1, <1>0
    <2>5. p[2] <= fin
        BY <2>3, <2>4, JustifiedReceivable
    <2>c. /\ p = <<p[1], p[2]>> /\ p[1] \in HonestValidators
          /\ bestJustified[p[1]] \in Nat /\ bestJustified'[p[1]] \in Nat
        BY <2>1, <1>0 DEF RecvTypes
    <2>d. p \in HonestValidators \X (0..fin) /\ bestJustified[p[1]] < p[2]
        BY <2>1, <2>4, <2>5, <2>c
    <2> QED BY <2>3, <2>d DEF OverdueJ
<1> QED BY <1>1, <1>2

LEMMA SharedShrinks ==
ASSUME TimeInv, now' = now,
       \/ Finalize
       \/ \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
       \/ UNCHANGED vars
PROVE  OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
<1> USE DEF Heights
<1>0. /\ now \in Nat /\ fin \in Nat /\ Delta \in Nat /\ Delta >= 1 /\ finTime \in [Nat -> Nat]
      /\ voteTime \in [HonestValidators -> [Nat -> Int]] /\ fVoteTime \in [FaultyValidators -> [Nat -> Int]]
      /\ bestFinalized \in [HonestValidators -> Nat] /\ bestJustified \in [HonestValidators -> Nat]
      /\ RecvTypes
    BY ConstantFacts DEF TimeInv, RecvTypes
<1>1. CASE Finalize
    <2>1. /\ fin' = fin + 1 /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
          /\ UNCHANGED <<bestFinalized, bestJustified, voteTime, fVoteTime>>
        BY <1>1 DEF Finalize
    <2> QED BY <2>1, <1>0, OverdueMono DEF OverdueMonoHyp
<1>2. CASE \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
    <2>1. PICK f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
        BY <1>2
    <2>2. /\ fVoteTime' = [fVoteTime EXCEPT ![f][h] = now]
          /\ UNCHANGED <<fin, finTime, bestFinalized, bestJustified, voteTime>>
        BY <2>1 DEF FaultyVote
    <2> QED BY <2>2, <1>0, OverdueMono DEF OverdueMonoHyp
<1>3. CASE UNCHANGED vars
    BY <1>3, <1>0, OverdueMono DEF vars, OverdueMonoHyp
<1> QED BY <1>1, <1>2, <1>3

LEMMA OverdueShrinks ==
ASSUME TimeInv, [Next]_vars, now' = now
PROVE  OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
<1> USE DEF Heights
<1>0. /\ now \in Nat /\ fin \in Nat /\ Delta \in Nat /\ Delta >= 1 /\ finTime \in [Nat -> Nat]
      /\ voteTime \in [HonestValidators -> [Nat -> Int]] /\ fVoteTime \in [FaultyValidators -> [Nat -> Int]]
      /\ bestFinalized \in [HonestValidators -> Nat] /\ bestJustified \in [HonestValidators -> Nat]
      /\ RecvTypes
    BY ConstantFacts DEF TimeInv, RecvTypes
<1>1. CASE Tick
    BY <1>1, <1>0 DEF Tick
<1>2. CASE \E v \in HonestValidators, h \in Heights : ReceiveFinalized(v, h)
    <2>1. PICK v \in HonestValidators, h \in Heights : ReceiveFinalized(v, h)
        BY <1>2
    <2>2. /\ bestFinalized[v] < h /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
          /\ UNCHANGED <<fin, finTime, bestJustified, fVoteTime>>
          /\ castVote(v, bestJustified[v], h, activeRounds[v])
        BY <2>1 DEF ReceiveFinalized
    <2>3. \A u \in HonestValidators : \A x \in Heights :
              voteTime'[u][x] = voteTime[u][x] \/ (voteTime[u][x] < 0 /\ voteTime'[u][x] = now)
        BY <2>2, <1>0, CastVoteFacts
    <2>4. OverdueMonoHyp
        BY <2>2, <2>3, <1>0 DEF OverdueMonoHyp
    <2> QED BY <2>4, OverdueMono
<1>3. CASE \E v \in HonestValidators, h \in Heights : ReceiveJustified(v, h)
    <2>1. PICK v \in HonestValidators, h \in Heights : ReceiveJustified(v, h)
        BY <1>3
    <2>2. /\ bestJustified[v] < h /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
          /\ UNCHANGED <<fin, finTime, bestFinalized, fVoteTime>>
          /\ castVote(v, h, bestFinalized[v], {r \in activeRounds[v] : r > h})
        BY <2>1 DEF ReceiveJustified
    <2>3. \A u \in HonestValidators : \A x \in Heights :
              voteTime'[u][x] = voteTime[u][x] \/ (voteTime[u][x] < 0 /\ voteTime'[u][x] = now)
        BY <2>2, <1>0, CastVoteFacts
    <2>4. OverdueMonoHyp
        <3>1. fin' \in Nat /\ fin <= fin'
            BY <2>2, <1>0
        <3>2. \A x \in Heights : x <= fin' /\ finTime'[x] + Delta <= now => x <= fin /\ finTime'[x] = finTime[x]
            BY <2>2, <1>0
        <3>3. \A u \in HonestValidators : \A x \in Heights : voteTime'[u][x] = voteTime[u][x] \/ voteTime'[u][x] = now
            BY <2>3
        <3>4. \A u \in FaultyValidators : \A x \in Heights : \/ fVoteTime'[u][x] = fVoteTime[u][x]
                                                             \/ fVoteTime'[u][x] = now
            BY <2>2
        <3>5. bestFinalized' \in [HonestValidators -> Heights] /\ bestJustified' \in [HonestValidators -> Heights]
            BY <2>2, <1>0
        <3>6. \A u \in HonestValidators : bestFinalized[u] <= bestFinalized'[u] /\ bestJustified[u] <= bestJustified'[u]
            BY <2>2, <1>0
        <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF OverdueMonoHyp
    <2> QED BY <2>4, OverdueMono
<1> QED BY <1>1, <1>2, <1>3, SharedShrinks DEF Next, EnvNext, HonestNext, FaultyNext

LEMMA EBOverdueShrinks ==
ASSUME TimeInv, [EveryBlockNext]_vars, now' = now
PROVE  OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
<1> USE DEF Heights
<1>0. /\ now \in Nat /\ fin \in Nat /\ Delta \in Nat /\ Delta >= 1 /\ finTime \in [Nat -> Nat]
      /\ voteTime \in [HonestValidators -> [Nat -> Int]] /\ fVoteTime \in [FaultyValidators -> [Nat -> Int]]
      /\ bestFinalized \in [HonestValidators -> Nat] /\ bestJustified \in [HonestValidators -> Nat]
      /\ RecvTypes
    BY ConstantFacts DEF TimeInv, RecvTypes
<1>1. CASE Tick
    BY <1>1, <1>0 DEF Tick
<1>2. CASE \E v \in HonestValidators, h \in Heights : EveryBlockReceiveFinalized(v, h)
    <2>1. PICK v \in HonestValidators, h \in Heights : EveryBlockReceiveFinalized(v, h)
        BY <1>2
    <2>2. /\ bestFinalized[v] < h /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
          /\ voteTime' = [voteTime EXCEPT ![v] =
                           [x \in Heights |-> IF bestFinalized[v] < x /\ x <= h THEN now ELSE voteTime[v][x]]]
          /\ UNCHANGED <<fin, finTime, bestJustified, fVoteTime>>
        BY <2>1 DEF EveryBlockReceiveFinalized
    <2>3. \A u \in HonestValidators : \A x \in Heights : voteTime'[u][x] = voteTime[u][x] \/ voteTime'[u][x] = now
        BY <2>2, <1>0
    <2>4. OverdueMonoHyp
        <3>1. fin' \in Nat /\ fin <= fin'
            BY <2>2, <1>0
        <3>2. \A x \in Heights : x <= fin' /\ finTime'[x] + Delta <= now => x <= fin /\ finTime'[x] = finTime[x]
            BY <2>2, <1>0
        <3>3. \A u \in HonestValidators : \A x \in Heights : voteTime'[u][x] = voteTime[u][x] \/ voteTime'[u][x] = now
            BY <2>3
        <3>4. \A u \in FaultyValidators : \A x \in Heights : \/ fVoteTime'[u][x] = fVoteTime[u][x]
                                                             \/ fVoteTime'[u][x] = now
            BY <2>2
        <3>5. bestFinalized' \in [HonestValidators -> Heights] /\ bestJustified' \in [HonestValidators -> Heights]
            BY <2>2, <1>0
        <3>6. \A u \in HonestValidators : bestFinalized[u] <= bestFinalized'[u] /\ bestJustified[u] <= bestJustified'[u]
            BY <2>2, <1>0
        <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF OverdueMonoHyp
    <2> QED BY <2>4, OverdueMono
<1>3. CASE \E v \in HonestValidators, h \in Heights : EveryBlockReceiveJustified(v, h)
    <2>1. PICK v \in HonestValidators, h \in Heights : EveryBlockReceiveJustified(v, h)
        BY <1>3
    <2>2. /\ bestJustified[v] < h /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
          /\ UNCHANGED <<fin, finTime, bestFinalized, voteTime, fVoteTime>>
        BY <2>1 DEF EveryBlockReceiveJustified
    <2> QED BY <2>2, <1>0, OverdueMono DEF OverdueMonoHyp
<1> QED BY <1>1, <1>2, <1>3, SharedShrinks DEF EveryBlockNext, EnvNext, EveryBlockHonestNext, FaultyNext

(**************************************************************************)
(* So the number of overdue messages does not grow while time stands      *)
(* still, and stays the same only if no overdue message is received.      *)
(**************************************************************************)
LEMMA OverdueCount ==
ASSUME TimeInv, OverdueF' \subseteq OverdueF, OverdueJ' \subseteq OverdueJ
PROVE  /\ Overdue' \in Nat /\ Overdue' <= Overdue
       /\ Overdue' = Overdue => OverdueF' = OverdueF /\ OverdueJ' = OverdueJ
<1>1. IsFiniteSet(OverdueF) /\ IsFiniteSet(OverdueJ) /\ Overdue \in Nat
    BY OverdueFacts
<1>2. /\ Cardinality(OverdueF') <= Cardinality(OverdueF)
      /\ Cardinality(OverdueF') = Cardinality(OverdueF) => OverdueF' = OverdueF
      /\ Cardinality(OverdueJ') <= Cardinality(OverdueJ)
      /\ Cardinality(OverdueJ') = Cardinality(OverdueJ) => OverdueJ' = OverdueJ
    BY <1>1, FS_Subset
<1>3. /\ Cardinality(OverdueF') \in Nat /\ Cardinality(OverdueF) \in Nat
      /\ Cardinality(OverdueJ') \in Nat /\ Cardinality(OverdueJ) \in Nat
    BY <1>1, FS_Subset, FS_CardinalityType
<1>4. Overdue' = Cardinality(OverdueF') + Cardinality(OverdueJ')
    BY DEF Overdue
<1> QED BY <1>2, <1>3, <1>4 DEF Overdue

(**************************************************************************)
(* An overdue block can be received; so can an overdue justification      *)
(* proof whose block is not overdue; and time can advance if no message   *)
(* is overdue.                                                            *)
(**************************************************************************)
LEMMA OverdueFGuard ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, <<v, h>> \in OverdueF
PROVE  /\ bestFinalized[v] < h /\ h <= fin /\ finTime[h] + delta <= now
       /\ bestFinalized \in [HonestValidators -> Heights]
<1>0. /\ now \in Nat /\ finTime[h] \in Nat /\ delta \in Nat /\ Delta \in Nat /\ delta <= Delta
      /\ bestFinalized[v] \in Nat /\ fin \in Nat
    BY ConstantFacts DEF TimeInv, RecvTypes, Heights
<1> QED BY <1>0 DEF OverdueF, TimeInv, RecvTypes

LEMMA OverdueJGuard ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, <<v, h>> \in OverdueJ, <<v, h>> \notin OverdueF
PROVE  /\ bestJustified[v] < h /\ h <= bestFinalized[v] /\ VotesSentBy(h, now - delta)
       /\ bestJustified \in [HonestValidators -> Heights]
<1>0. /\ now \in Nat /\ fin \in Nat /\ h \in Nat /\ finTime[h] \in Nat /\ delta \in Nat /\ Delta \in Nat
      /\ delta <= Delta /\ bestFinalized[v] \in Nat /\ bestJustified[v] \in Nat /\ RecvTypes
    BY ConstantFacts DEF TimeInv, RecvTypes, Heights
<1>1. VotesSentBy(h, now - Delta) /\ bestJustified[v] < h /\ h >= 1
    BY <1>0 DEF OverdueJ
<1>2. h <= fin /\ finTime[h] + delta <= now - Delta
    BY <1>0, <1>1, JustifiedReceivable
<1>3. h <= bestFinalized[v]
    <2> SUFFICES ASSUME bestFinalized[v] < h
                 PROVE  FALSE
        BY <1>0
    <2>1. finTime[h] + Delta <= now /\ h \in 0..fin
        BY <1>0, <1>2
    <2> QED BY <2>1 DEF OverdueF
<1>4. VotesSentBy(h, now - delta)
    <2>1. VotersBy(h, now - Delta) \subseteq VotersBy(h, now - delta)
        BY <1>0 DEF VotersBy, RecvTypes
    <2> QED BY <1>1, <2>1, QuorumAssumption DEF VotesSentBy, VotersBy, Validators
<1> QED BY <1>1, <1>3, <1>4 DEF TimeInv, RecvTypes

LEMMA EnabledReceiveF ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, <<v, h>> \in OverdueF
PROVE  ENABLED <<ReceiveFinalized(v, h)>>_vars
<1>1. CASE bestJustified[v] < h /\ voteTime[v][Round(bestJustified[v], h)] < 0
    BY <1>1, OverdueFGuard, ExpandENABLED DEF ReceiveFinalized, castVote, vars
<1>2. CASE bestJustified[v] < h /\ ~(voteTime[v][Round(bestJustified[v], h)] < 0)
    BY <1>2, OverdueFGuard, ExpandENABLED DEF ReceiveFinalized, castVote, vars
<1>3. CASE ~(bestJustified[v] < h)
    BY <1>3, OverdueFGuard, ExpandENABLED DEF ReceiveFinalized, castVote, vars
<1> QED BY <1>1, <1>2, <1>3

LEMMA EnabledReceiveJ ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, <<v, h>> \in OverdueJ, <<v, h>> \notin OverdueF
PROVE  ENABLED <<ReceiveJustified(v, h)>>_vars
<1>1. CASE h < bestFinalized[v] /\ voteTime[v][Round(h, bestFinalized[v])] < 0
    BY <1>1, OverdueJGuard, ExpandENABLED DEF ReceiveJustified, castVote, vars
<1>2. CASE h < bestFinalized[v] /\ ~(voteTime[v][Round(h, bestFinalized[v])] < 0)
    BY <1>2, OverdueJGuard, ExpandENABLED DEF ReceiveJustified, castVote, vars
<1>3. CASE ~(h < bestFinalized[v])
    BY <1>3, OverdueJGuard, ExpandENABLED DEF ReceiveJustified, castVote, vars
<1> QED BY <1>1, <1>2, <1>3

LEMMA EnabledEBReceiveF ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, <<v, h>> \in OverdueF
PROVE  ENABLED <<EveryBlockReceiveFinalized(v, h)>>_vars
BY OverdueFGuard, ExpandENABLED DEF EveryBlockReceiveFinalized, vars

LEMMA EnabledEBReceiveJ ==
ASSUME TimeInv, NEW v \in HonestValidators, NEW h \in Heights, <<v, h>> \in OverdueJ, <<v, h>> \notin OverdueF
PROVE  ENABLED <<EveryBlockReceiveJustified(v, h)>>_vars
BY OverdueJGuard, ExpandENABLED DEF EveryBlockReceiveJustified, vars

LEMMA EnabledTick ==
ASSUME TimeInv, Overdue = 0
PROVE  ENABLED <<Tick>>_vars
<1>0. /\ now \in Nat /\ fin \in Nat /\ Delta \in Nat
      /\ bestFinalized \in [HonestValidators -> Nat] /\ bestJustified \in [HonestValidators -> Nat]
    BY ConstantFacts DEF TimeInv, RecvTypes, Heights
<1>e. OverdueF = {} /\ OverdueJ = {}
    <2>1. IsFiniteSet(OverdueF) /\ IsFiniteSet(OverdueJ)
        BY OverdueFacts
    <2>2. Cardinality(OverdueF) \in Nat /\ Cardinality(OverdueJ) \in Nat
        BY <2>1, FS_CardinalityType
    <2> QED BY <2>1, <2>2, FS_EmptySet DEF Overdue
<1>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
    <2> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in 0..fin, finTime[h] + Delta <= now,
                        bestFinalized[v] < h
                 PROVE  <<v, h>> \in OverdueF
        BY <1>0, <1>e
    <2> QED BY DEF OverdueF
<1>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
    <2> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, VotesSentBy(h, now - Delta),
                        bestJustified[v] < h
                 PROVE  <<v, h>> \in OverdueJ
        BY <1>0, <1>e DEF Heights
    <2>0. bestJustified[v] \in Nat /\ now \in Nat /\ Delta \in Nat
        BY <1>0
    <2>1. h \in Nat /\ h >= 1 /\ now - Delta \in Int
        BY <2>0 DEF Heights
    <2>2. h <= fin
        BY <2>1, JustifiedReceivable
    <2> QED BY <2>1, <2>2 DEF OverdueJ
<1> QED BY <1>0, <1>1, <1>2, ExpandENABLED DEF Tick, vars

(**************************************************************************)
(* The temporal assumptions of the liveness proof, in the model with      *)
(* faulty votes (and hence the silent one) and in voting on every block.  *)
(**************************************************************************)
TimeH == []TimeInv /\ [][Next]_vars /\ Fairness

EBTimeH == []TimeInv /\ [][EveryBlockNext]_vars /\ EveryBlockFairness

TimeHyp == TimeH \/ EBTimeH

(**************************************************************************)
(* At time $t$ with $n$ overdue messages, time eventually passes $t$, or  *)
(* the number of overdue messages drops.                                  *)
(**************************************************************************)
Q(t, n) == now > t \/ (TimeInv /\ now = t /\ Overdue < n)

(**************************************************************************)
(* A step that advances the clock by at most one, and makes no message    *)
(* overdue if it keeps the clock, keeps the time and every overdue        *)
(* message, or makes Q true.                                              *)
(**************************************************************************)
LEMMA StandOrDrop ==
ASSUME NEW t \in Nat, NEW n \in Nat, TimeInv, TimeInv', now = t, Overdue = n,
       now' = now \/ now' = now + 1,
       now' = now => OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
PROVE  \/ now' = now /\ OverdueF' = OverdueF /\ OverdueJ' = OverdueJ /\ Overdue' = n
       \/ Q(t, n)'
<1>0. now \in Nat
    BY DEF TimeInv, RecvTypes
<1>1. CASE now' = now + 1
    BY <1>0, <1>1 DEF Q
<1>2. CASE now' = now
    <2>1. /\ Overdue' \in Nat /\ Overdue' <= Overdue
          /\ Overdue' = Overdue => OverdueF' = OverdueF /\ OverdueJ' = OverdueJ
        BY <1>2, OverdueCount
    <2> QED BY <1>2, <2>1 DEF Q
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* What a step of each model gives StandOrDrop.                           *)
(**************************************************************************)
LEMMA StepFacts ==
ASSUME TimeInv, [Next]_vars
PROVE  /\ TimeInv' /\ (now' = now \/ now' = now + 1)
       /\ now' = now => OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
<1>1. now' = now \/ now' = now + 1
    BY DEF Next, EnvNext, HonestNext, FaultyNext, Finalize, Tick, ReceiveFinalized, ReceiveJustified, FaultyVote, vars
<1> QED BY <1>1, TimeInvStep, OverdueShrinks

LEMMA EBStepFacts ==
ASSUME TimeInv, [EveryBlockNext]_vars
PROVE  /\ TimeInv' /\ (now' = now \/ now' = now + 1)
       /\ now' = now => OverdueF' \subseteq OverdueF /\ OverdueJ' \subseteq OverdueJ
<1>1. now' = now \/ now' = now + 1
    BY DEF EveryBlockNext, EnvNext, EveryBlockHonestNext, FaultyNext, Finalize, Tick, EveryBlockReceiveFinalized, EveryBlockReceiveJustified, FaultyVote, vars
<1> QED BY <1>1, EBTimeInvStep, EBOverdueShrinks

(**************************************************************************)
(* (WF1) for the receive action of an overdue block, of an overdue        *)
(* justification proof whose block is not overdue, and for Tick when no   *)
(* message is overdue, in each model.                                     *)
(**************************************************************************)
LEMMA ProgressF ==
ASSUME NEW t, t \in Nat, NEW n, n \in Nat, NEW v, v \in HonestValidators, NEW h, h \in Heights
PROVE  TimeHyp => (TimeInv /\ now = t /\ Overdue = n /\ <<v, h>> \in OverdueF ~> Q(t, n))
<1> DEFINE P == TimeInv /\ now = t /\ Overdue = n /\ <<v, h>> \in OverdueF
<1>1. P /\ [Next]_vars => P' \/ Q(t, n)'
    BY StepFacts, StandOrDrop
<1>2. P /\ <<ReceiveFinalized(v, h)>>_vars => Q(t, n)'
    <2> SUFFICES ASSUME P, <<ReceiveFinalized(v, h)>>_vars
                 PROVE  Q(t, n)'
        OBVIOUS
    <2>1. [Next]_vars /\ <<v, h>> \notin OverdueF'
        BY DEF Next, HonestNext, ReceiveFinalized, OverdueF, TimeInv, RecvTypes, Heights
    <2> QED BY <2>1, StepFacts, StandOrDrop
<1>3. P => ENABLED <<ReceiveFinalized(v, h)>>_vars
    BY EnabledReceiveF
<1>4. TimeH => WF_vars(ReceiveFinalized(v, h))
    BY Isa DEF TimeH, Fairness
<1>5. P /\ [EveryBlockNext]_vars => P' \/ Q(t, n)'
    BY EBStepFacts, StandOrDrop
<1>6. P /\ <<EveryBlockReceiveFinalized(v, h)>>_vars => Q(t, n)'
    <2> SUFFICES ASSUME P, <<EveryBlockReceiveFinalized(v, h)>>_vars
                 PROVE  Q(t, n)'
        OBVIOUS
    <2>1. [EveryBlockNext]_vars /\ <<v, h>> \notin OverdueF'
        BY DEF EveryBlockNext, EveryBlockHonestNext, EveryBlockReceiveFinalized, OverdueF, TimeInv, RecvTypes, Heights
    <2> QED BY <2>1, EBStepFacts, StandOrDrop
<1>7. P => ENABLED <<EveryBlockReceiveFinalized(v, h)>>_vars
    BY EnabledEBReceiveF
<1>8. EBTimeH => WF_vars(EveryBlockReceiveFinalized(v, h))
    BY Isa DEF EBTimeH, EveryBlockFairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, PTL DEF TimeHyp, TimeH, EBTimeH

LEMMA ProgressJ ==
ASSUME NEW t, t \in Nat, NEW n, n \in Nat, NEW v, v \in HonestValidators, NEW h, h \in Heights
PROVE  TimeHyp => (TimeInv /\ now = t /\ Overdue = n /\ <<v, h>> \in OverdueJ /\ <<v, h>> \notin OverdueF ~> Q(t, n))
<1> DEFINE P == TimeInv /\ now = t /\ Overdue = n /\ <<v, h>> \in OverdueJ /\ <<v, h>> \notin OverdueF
<1>1. P /\ [Next]_vars => P' \/ Q(t, n)'
    BY StepFacts, StandOrDrop
<1>2. P /\ <<ReceiveJustified(v, h)>>_vars => Q(t, n)'
    <2> SUFFICES ASSUME P, <<ReceiveJustified(v, h)>>_vars
                 PROVE  Q(t, n)'
        OBVIOUS
    <2>1. [Next]_vars /\ <<v, h>> \notin OverdueJ'
        BY DEF Next, HonestNext, ReceiveJustified, OverdueJ, TimeInv, RecvTypes, Heights
    <2> QED BY <2>1, StepFacts, StandOrDrop
<1>3. P => ENABLED <<ReceiveJustified(v, h)>>_vars
    BY EnabledReceiveJ
<1>4. TimeH => WF_vars(ReceiveJustified(v, h))
    BY Isa DEF TimeH, Fairness
<1>5. P /\ [EveryBlockNext]_vars => P' \/ Q(t, n)'
    BY EBStepFacts, StandOrDrop
<1>6. P /\ <<EveryBlockReceiveJustified(v, h)>>_vars => Q(t, n)'
    <2> SUFFICES ASSUME P, <<EveryBlockReceiveJustified(v, h)>>_vars
                 PROVE  Q(t, n)'
        OBVIOUS
    <2>1. [EveryBlockNext]_vars /\ <<v, h>> \notin OverdueJ'
        BY DEF EveryBlockNext, EveryBlockHonestNext, EveryBlockReceiveJustified, OverdueJ, TimeInv, RecvTypes, Heights
    <2> QED BY <2>1, EBStepFacts, StandOrDrop
<1>7. P => ENABLED <<EveryBlockReceiveJustified(v, h)>>_vars
    BY EnabledEBReceiveJ
<1>8. EBTimeH => WF_vars(EveryBlockReceiveJustified(v, h))
    BY Isa DEF EBTimeH, EveryBlockFairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, PTL DEF TimeHyp, TimeH, EBTimeH

LEMMA ProgressTick ==
ASSUME NEW t, t \in Nat
PROVE  TimeHyp => (TimeInv /\ now = t /\ Overdue = 0 ~> now > t)
<1> DEFINE P == TimeInv /\ now = t /\ Overdue = 0
<1>1. P /\ [Next]_vars => P' \/ (now > t)'
    BY StepFacts, StandOrDrop, OverdueCount DEF Q
<1>2. P /\ [EveryBlockNext]_vars => P' \/ (now > t)'
    BY EBStepFacts, StandOrDrop, OverdueCount DEF Q
<1>3. P /\ <<Tick>>_vars => (now > t)'
    BY DEF Tick, TimeInv, RecvTypes
<1>4. P => ENABLED <<Tick>>_vars
    BY EnabledTick
<1>5. TimeHyp => WF_vars(Tick)
    BY DEF TimeHyp, TimeH, Fairness, EBTimeH, EveryBlockFairness
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TimeHyp, TimeH, EBTimeH

(**************************************************************************)
(* At time $t$ with $n$ overdue messages, time passes $t$ or the number   *)
(* drops: some overdue message is received, or Tick is enabled.           *)
(**************************************************************************)
StepAt(t, n) == TimeHyp => (TimeInv /\ now = t /\ Overdue = n ~> Q(t, n))

LEMMA ProgressStep ==
ASSUME NEW t, t \in Nat, NEW n, n \in Nat
PROVE  StepAt(t, n)
<1> DEFINE PF(v, h) == TimeInv /\ now = t /\ Overdue = n /\ <<v, h>> \in OverdueF
           PJ(v, h) == TimeInv /\ now = t /\ Overdue = n /\ <<v, h>> \in OverdueJ /\ <<v, h>> \notin OverdueF
           P0 == TimeInv /\ now = t /\ Overdue = 0
<1>1. TimeHyp => \A v \in HonestValidators : \A h \in Heights : [](PF(v, h) => <>Q(t, n))
    <2> SUFFICES ASSUME NEW v, v \in HonestValidators, NEW h, h \in Heights
                 PROVE  TimeHyp => [](PF(v, h) => <>Q(t, n))
        OBVIOUS
    <2> QED BY ProgressF, PTL
<1>2. TimeHyp => \A v \in HonestValidators : \A h \in Heights : [](PJ(v, h) => <>Q(t, n))
    <2> SUFFICES ASSUME NEW v, v \in HonestValidators, NEW h, h \in Heights
                 PROVE  TimeHyp => [](PJ(v, h) => <>Q(t, n))
        OBVIOUS
    <2> QED BY ProgressJ, PTL
<1>3. TimeHyp => [](P0 => <>Q(t, n))
    <2>1. TimeHyp => (P0 ~> now > t)
        BY ProgressTick
    <2>2. now > t => Q(t, n)
        BY DEF Q
    <2> QED BY <2>1, <2>2, PTL
<1>4. /\ (\A v \in HonestValidators : \A h \in Heights : [](PF(v, h) => <>Q(t, n)))
         <=> [](\A v \in HonestValidators : \A h \in Heights : PF(v, h) => <>Q(t, n))
      /\ (\A v \in HonestValidators : \A h \in Heights : [](PJ(v, h) => <>Q(t, n)))
         <=> [](\A v \in HonestValidators : \A h \in Heights : PJ(v, h) => <>Q(t, n))
    OBVIOUS
<1>5. TimeInv /\ now = t /\ Overdue = n
      => P0 \/ \E v \in HonestValidators : \E h \in Heights : PF(v, h) \/ PJ(v, h)
    <2> SUFFICES ASSUME TimeInv, now = t, Overdue = n
                 PROVE  P0 \/ \E v \in HonestValidators : \E h \in Heights : PF(v, h) \/ PJ(v, h)
        OBVIOUS
    <2>1. CASE OverdueF /= {}
        <3>1. PICK p \in OverdueF : TRUE
            BY <2>1
        <3>2. p = <<p[1], p[2]>> /\ p[1] \in HonestValidators /\ p[2] \in Heights
            BY DEF OverdueF, Heights
        <3> QED BY <3>1, <3>2
    <2>2. CASE OverdueF = {} /\ OverdueJ /= {}
        <3>1. PICK p \in OverdueJ : TRUE
            BY <2>2
        <3>2. p = <<p[1], p[2]>> /\ p[1] \in HonestValidators /\ p[2] \in Heights
            BY DEF OverdueJ, Heights
        <3> QED BY <2>2, <3>1, <3>2
    <2>3. CASE OverdueF = {} /\ OverdueJ = {}
        BY <2>3, FS_EmptySet DEF Overdue
    <2> QED BY <2>1, <2>2, <2>3
<1>6. /\ \A v \in HonestValidators : \A h \in Heights : PF(v, h) => <>Q(t, n)
      /\ \A v \in HonestValidators : \A h \in Heights : PJ(v, h) => <>Q(t, n)
      /\ P0 => <>Q(t, n)
      => (TimeInv /\ now = t /\ Overdue = n => <>Q(t, n))
    BY <1>5
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>6, PTL DEF StepAt

(**************************************************************************)
(* At time $t$ with at most $n$ overdue messages, time eventually passes  *)
(* $t$, by induction on $n$.                                              *)
(**************************************************************************)
Settles(t, n) == TimeHyp => (TimeInv /\ now = t /\ Overdue <= n ~> now > t)

LEMMA SettlesAll ==
ASSUME NEW t, t \in Nat
PROVE  \A n \in Nat : Settles(t, n)
<1>i. TimeHyp => []TimeInv
    BY PTL DEF TimeHyp, TimeH, EBTimeH
<1>f. TimeInv => Overdue \in Nat
    BY OverdueFacts
<1>s. \A n \in Nat : StepAt(t, n)
    BY ProgressStep
<1>a. ASSUME NEW n, n \in Nat
      PROVE  TimeHyp => /\ [](TimeInv /\ now = t /\ Overdue <= n + 1
                              => (TimeInv /\ now = t /\ Overdue <= n) \/ (TimeInv /\ now = t /\ Overdue = n + 1))
                        /\ [](TimeInv /\ now = t /\ Overdue < n + 1 => TimeInv /\ now = t /\ Overdue <= n)
    <2> USE <1>a
    <2>1. TimeInv /\ now = t /\ Overdue <= n + 1
          => (TimeInv /\ now = t /\ Overdue <= n) \/ (TimeInv /\ now = t /\ Overdue = n + 1)
        BY <1>f
    <2>2. TimeInv /\ now = t /\ Overdue < n + 1 => TimeInv /\ now = t /\ Overdue <= n
        BY <1>f
    <2> QED BY <2>1, <2>2, PTL
<1> HIDE DEF StepAt
<1>1. Settles(t, 0)
    <2>1. StepAt(t, 0)
        BY <1>s
    <2>2. TimeInv /\ now = t /\ Overdue <= 0 => TimeInv /\ now = t /\ Overdue = 0
        BY <1>f
    <2>3. ~(TimeInv /\ now = t /\ Overdue < 0)
        BY <1>f
    <2> QED BY <1>i, <2>1, <2>2, <2>3, PTL DEF Settles, StepAt, Q
<1>2. ASSUME NEW n \in Nat, Settles(t, n)
      PROVE  Settles(t, n + 1)
    <2>1. StepAt(t, n + 1)
        BY <1>s
    <2>2. TimeHyp => /\ [](TimeInv /\ now = t /\ Overdue <= n + 1
                            => (TimeInv /\ now = t /\ Overdue <= n) \/ (TimeInv /\ now = t /\ Overdue = n + 1))
                      /\ [](TimeInv /\ now = t /\ Overdue < n + 1 => TimeInv /\ now = t /\ Overdue <= n)
        BY <1>a
    <2> QED BY <1>2, <2>1, <2>2, PTL DEF Settles, StepAt, Q
<1> HIDE DEF Settles
<1> QED BY <1>1, <1>2, NatInduction, Isa

(**************************************************************************)
(* The clock moves from $t$ to $t + 1$: it passes $t$, by one at a time.  *)
(**************************************************************************)
LEMMA NextTime ==
ASSUME NEW t, t \in Nat
PROVE  TimeHyp => (now = t ~> now = t + 1)
<1> DEFINE M(n) == TimeInv /\ now = t /\ Overdue <= n
<1>1. TimeHyp => \A n \in Nat : [](M(n) => <>(now > t))
    <2> SUFFICES ASSUME NEW n \in Nat
                 PROVE  TimeHyp => [](M(n) => <>(now > t))
        OBVIOUS
    <2>1. Settles(t, n)
        BY SettlesAll
    <2> QED BY <2>1, PTL DEF Settles
<1>2. (\A n \in Nat : [](M(n) => <>(now > t))) <=> [](\A n \in Nat : M(n) => <>(now > t))
    OBVIOUS
<1>3. (\A n \in Nat : M(n) => <>(now > t)) => (TimeInv /\ now = t => <>(now > t))
    BY OverdueFacts
<1>4. /\ TimeInv /\ now = t /\ [Next]_vars => (now = t)' \/ (now = t + 1)'
      /\ TimeInv /\ now = t /\ [EveryBlockNext]_vars => (now = t)' \/ (now = t + 1)'
    BY StepFacts, EBStepFacts
<1>5. TimeInv /\ now > t => ~(now = t)
    BY DEF TimeInv, RecvTypes
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TimeHyp, TimeH, EBTimeH

(**************************************************************************)
(* From time 0, the clock reaches every time $t$, by induction on $t$.    *)
(**************************************************************************)
Up(t) == TimeHyp => (now = 0 ~> now = t)

LEMMA UpAll == \A t \in Nat : Up(t)
<1>1. Up(0)
    BY PTL DEF Up
<1>2. ASSUME NEW t \in Nat, Up(t)
      PROVE  Up(t + 1)
    <2>1. TimeHyp => (now = t ~> now = t + 1)
        BY NextTime
    <2> QED BY <1>2, <2>1, PTL DEF Up
<1> HIDE DEF Up
<1> QED BY <1>1, <1>2, NatInduction, Isa

(**************************************************************************)
(* Time advances in every behavior of FairSpec, FairSilentSpec, and       *)
(* FairEveryBlockSpec.                                                    *)
(**************************************************************************)
THEOREM TimeTheorem == FairSpec => TimeAdvances
<1>1. FairSpec => TimeHyp
    BY TimeInvTheorem, PTL DEF FairSpec, TimeHyp, TimeH, Spec
<1> SUFFICES ASSUME NEW t \in Nat
             PROVE  FairSpec => (now = 0 ~> now = t)
    BY DEF TimeAdvances
<1>2. Up(t)
    BY UpAll
<1> QED BY <1>1, <1>2, PTL DEF Up

THEOREM SilentTimeTheorem == FairSilentSpec => TimeAdvances
<1>1. [SilentNext]_vars => [Next]_vars
    BY DEF SilentNext, Next
<1>2. FairSilentSpec => FairSpec
    BY <1>1, PTL DEF FairSilentSpec, SilentSpec, FairSpec, Spec
<1> QED BY <1>2, TimeTheorem

THEOREM EveryBlockTimeTheorem == FairEveryBlockSpec => TimeAdvances
<1>1. FairEveryBlockSpec => TimeHyp
    BY EBTimeInvTheorem, PTL DEF FairEveryBlockSpec, TimeHyp, EBTimeH, EveryBlockSpec
<1> SUFFICES ASSUME NEW t \in Nat
             PROVE  FairEveryBlockSpec => (now = 0 ~> now = t)
    BY DEF TimeAdvances
<1>2. Up(t)
    BY UpAll
<1> QED BY <1>1, <1>2, PTL DEF Up

=============================================================================