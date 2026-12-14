-------------------- MODULE BeefyRT_proofs ----------------------------------
(**************************************************************************)
(* TLAPS proofs of three properties of the base real-time model with      *)
(* faulty votes (Spec of BeefyRT.tla), about what the honest validators   *)
(* have received. Every receivable height lies at most Gamma above the    *)
(* finalized height of every honest validator (ReceiveBound(Gamma)), and  *)
(* so does the finalized height of every honest validator, which is       *)
(* genesis or receivable (FinalizedSpread(Gamma)). And once the           *)
(* justification proof of a height has been complete for more than Delta, *)
(* every honest validator has received its justification or that of a     *)
(* higher height (JustifiedWithin(Delta)), whether honest or faulty       *)
(* validators cast the votes.                                             *)
(*                                                                        *)
(* The inductive invariant IndInv consists of the timing facts these      *)
(* need. BeefyRTSilent_proofs.tla and BeefyRTEveryBlock_proofs.tla prove  *)
(* the first two properties for SilentSpec and EveryBlockSpec from their  *)
(* own invariants. How far the justified heights lie below the finalized  *)
(* ones has no bound in Spec (BeefyRTLadder_proofs.tla).                  *)
(**************************************************************************)
EXTENDS BeefyRT, TLAPS, NaturalsInduction

(**************************************************************************)
(* The inductive invariant                                                *)
(**************************************************************************)

(**************************************************************************)
(* The types of the variables that the invariant mentions.                *)
(**************************************************************************)
RecvTypes ==
    /\ now \in Nat
    /\ fin \in Heights
    /\ finTime \in [Heights -> Nat]
    /\ bestFinalized \in [HonestValidators -> Heights]
    /\ bestJustified \in [HonestValidators -> Heights]
    /\ voteTime \in [HonestValidators -> [Heights -> Int]]
    /\ fVoteTime \in [FaultyValidators -> [Heights -> Int]]

(**************************************************************************)
(* Finalization times: genesis at time 0, no height finalized in the      *)
(* future, and consecutive finalizations at least FinPeriod apart.        *)
(**************************************************************************)
FinTimes ==
    /\ finTime[0] = 0
    /\ \A h \in 0..fin : finTime[h] <= now
    /\ \A h \in 0..fin : h + 1 <= fin => finTime[h] + FinPeriod <= finTime[h + 1]

(**************************************************************************)
(* The finalized height of every honest validator is finalized, and it is *)
(* genesis or receivable.                                                 *)
(**************************************************************************)
FinalizedViews ==
    \A v \in HonestValidators :
        /\ bestFinalized[v] <= fin
        /\ bestFinalized[v] = 0 \/ finTime[bestFinalized[v]] + delta <= now

(**************************************************************************)
(* Every finalized height whose maximum delay has passed is received.     *)
(**************************************************************************)
FinalizedDeadline ==
    \A v \in HonestValidators : \A h \in 0..fin :
        finTime[h] + Delta < now => h <= bestFinalized[v]

(**************************************************************************)
(* Every height whose justification proof has been complete for more than *)
(* Delta is received: it is at or below the justified height of every     *)
(* honest validator.                                                      *)
(**************************************************************************)
JustifiedDeadline ==
    \A v \in HonestValidators : \A h \in Heights :
        VotesSentBy(h, now - Delta - 1) => h <= bestJustified[v]

IndInv ==
    /\ RecvTypes
    /\ FinTimes
    /\ FinalizedViews
    /\ FinalizedDeadline
    /\ JustifiedDeadline

(**************************************************************************)
(* Arithmetic                                                             *)
(**************************************************************************)

(**************************************************************************)
(* The delays are natural numbers, and the minimum time between           *)
(* finalizations is positive.                                             *)
(**************************************************************************)
LEMMA ConstantFacts ==
    /\ delta \in Nat /\ delta >= 1
    /\ Delta \in Nat /\ delta <= Delta
    /\ FinPeriod \in Nat /\ FinPeriod >= 1
BY ConstantsAssumption DEF FinPeriod

(**************************************************************************)
(* MaxFin rounds up: $FinPeriod \cdot MaxFin(x) \geq x$.                  *)
(**************************************************************************)
LEMMA MaxFinFacts ==
ASSUME NEW x \in Nat
PROVE  /\ MaxFin(x) \in Nat
       /\ FinPeriod * MaxFin(x) >= x
BY ConstantFacts DEF MaxFin

(**************************************************************************)
(* Gamma is a positive natural number, and Gamma finalizations take       *)
(* longer than Delta - delta.                                             *)
(**************************************************************************)
LEMMA GammaFacts == Gamma \in Nat /\ Gamma >= 1 /\ FinPeriod * Gamma > Delta - delta
<1>1. Delta - delta + 1 \in Nat
    BY ConstantFacts
<1> QED BY ConstantFacts, <1>1, MaxFinFacts DEF Gamma

(**************************************************************************)
(* Finalizations $n$ heights apart are at least $n \cdot FinPeriod$ apart *)
(* in time, by induction on $n$.                                          *)
(**************************************************************************)
LEMMA Spacing ==
ASSUME RecvTypes, FinTimes
PROVE  \A n \in Nat : \A h \in Nat : h + n <= fin =>
           finTime[h] + FinPeriod * n <= finTime[h + n]
<1>0. FinPeriod \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat]
    BY ConstantFacts DEF RecvTypes, Heights
<1> DEFINE S(n) == \A h \in Nat : h + n <= fin => finTime[h] + FinPeriod * n <= finTime[h + n]
<1>1. S(0)
    BY <1>0
<1>2. ASSUME NEW n \in Nat, S(n)
      PROVE  S(n + 1)
    <2> SUFFICES ASSUME NEW h \in Nat, h + (n + 1) <= fin
                 PROVE  finTime[h] + FinPeriod * (n + 1) <= finTime[h + (n + 1)]
        OBVIOUS
    <2>1. h + n <= fin
        BY <1>0
    <2>2. finTime[h] + FinPeriod * n <= finTime[h + n]
        BY <1>2, <2>1 DEF S
    <2>3. finTime[h + n] + FinPeriod <= finTime[h + n + 1]
        BY DEF RecvTypes, Heights, FinTimes
    <2> DEFINE a == finTime[h]
               b == finTime[h + n]
               c == finTime[h + n + 1]
               x == FinPeriod * n
    <2>4. a \in Nat /\ b \in Nat /\ c \in Nat /\ x \in Nat
        BY <1>0
    <2>5. FinPeriod * (n + 1) = x + FinPeriod
        BY <1>0
    <2> HIDE DEF a, b, c, x
    <2>6. a + x <= b /\ b + FinPeriod <= c
        BY <2>2, <2>3 DEF a, b, c, x
    <2>7. a + (x + FinPeriod) <= c
        BY <2>4, <2>6, <1>0
    <2> QED BY <2>5, <2>7 DEF a, c
<1> HIDE DEF S
<1>3. \A n \in Nat : S(n)
    BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF S

(**************************************************************************)
(* The same in the form used below: if $h_1 + n \leq h_2$, the            *)
(* finalization of $h_2$ is at least $n \cdot FinPeriod$ after that of    *)
(* $h_1$.                                                                 *)
(**************************************************************************)
LEMMA SpacingAtLeast ==
ASSUME RecvTypes, FinTimes, NEW h1 \in Nat, NEW h2 \in Nat, NEW n \in Nat,
       h1 + n <= h2, h2 <= fin
PROVE  finTime[h1] + FinPeriod * n <= finTime[h2]
<1>0. FinPeriod \in Nat /\ finTime \in [Nat -> Nat]
    BY ConstantFacts DEF RecvTypes, Heights
<1> DEFINE m == h2 - h1
<1>1. m \in Nat /\ h1 + m <= fin /\ h1 + m = h2 /\ n <= m
    OBVIOUS
<1>2. finTime[h1] + FinPeriod * m <= finTime[h1 + m]
    BY Spacing
<1>3. FinPeriod * n <= FinPeriod * m
    BY <1>0
<1> DEFINE a == finTime[h1]
           b == finTime[h2]
           x == FinPeriod * n
           y == FinPeriod * m
<1>4. a \in Nat /\ b \in Nat /\ x \in Int /\ y \in Int
    BY <1>0
<1> HIDE DEF a, b, x, y, m
<1>5. a + y <= b /\ x <= y
    BY <1>1, <1>2, <1>3 DEF a, b, x, y
<1> QED BY <1>4, <1>5 DEF a, b, x

(**************************************************************************)
(* Votes                                                                  *)
(**************************************************************************)

(**************************************************************************)
(* The empty set is not a quorum, since two quorums share an honest       *)
(* validator.                                                             *)
(**************************************************************************)
LEMMA EmptyNotQuorum == {} \notin Quorums
BY QuorumAssumption

(**************************************************************************)
(* In a step, every vote stays as it is or is cast at the current time.   *)
(**************************************************************************)
VotesGrow ==
    /\ \A u \in HonestValidators : \A x \in Heights :
           voteTime'[u][x] = voteTime[u][x] \/ (voteTime[u][x] < 0 /\ voteTime'[u][x] = now)
    /\ \A f \in FaultyValidators : \A x \in Heights :
           fVoteTime'[f][x] = fVoteTime[f][x] \/ (fVoteTime[f][x] < 0 /\ fVoteTime'[f][x] = now)

(**************************************************************************)
(* The effect of castVote: it changes at most one vote of $v$, from not   *)
(* cast to cast now.                                                      *)
(**************************************************************************)
LEMMA CastVoteFacts ==
ASSUME RecvTypes, NEW v \in HonestValidators, NEW j, NEW f, NEW rounds, castVote(v, j, f, rounds)
PROVE  /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              voteTime'[u][x] = voteTime[u][x] \/ (voteTime[u][x] < 0 /\ voteTime'[u][x] = now)
<1> DEFINE r == Round(j, f)
<1>1. voteTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
    BY DEF RecvTypes
<1>2. \/ voteTime' = voteTime
      \/ voteTime[v][r] < 0 /\ voteTime' = [voteTime EXCEPT ![v][r] = now]
    BY DEF castVote
<1> HIDE DEF r
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* A step that only adds votes cast now does not change the voters by an  *)
(* earlier time, and hence not whether a justification proof was complete *)
(* by then.                                                               *)
(**************************************************************************)
LEMMA EarlierVotes ==
ASSUME RecvTypes, VotesGrow, NEW h \in Heights, NEW t \in Int, t < now
PROVE  VotesSentBy(h, t)' <=> VotesSentBy(h, t)
<1>1. /\ voteTime \in [HonestValidators -> [Heights -> Int]]
      /\ fVoteTime \in [FaultyValidators -> [Heights -> Int]]
      /\ now \in Nat
    BY DEF RecvTypes
<1>2. VotersBy(h, t)' = VotersBy(h, t)
    BY <1>1 DEF VotersBy, VotesGrow
<1> QED BY <1>2 DEF VotesSentBy

(**************************************************************************)
(* A step that keeps the clock, only adds votes cast now, and lowers no   *)
(* justified height preserves JustifiedDeadline: a justification proof    *)
(* that was complete more than Delta ago was complete then before the     *)
(* step as well.                                                          *)
(**************************************************************************)
LEMMA JustifiedDeadlineKept ==
ASSUME RecvTypes, JustifiedDeadline, now' = now, VotesGrow,
       \A u \in HonestValidators : bestJustified'[u] \in Int /\ bestJustified[u] <= bestJustified'[u]
PROVE  JustifiedDeadline'
<1>0. now \in Nat /\ Delta \in Nat /\ bestJustified \in [HonestValidators -> Nat]
    BY ConstantFacts DEF RecvTypes, Heights
<1> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, VotesSentBy(h, now - Delta - 1)'
             PROVE  h <= bestJustified'[v]
    BY DEF JustifiedDeadline
<1>1. PICK t \in Int : t = now - Delta - 1
    BY <1>0
<1>2. VotesSentBy(h, t)'
    BY <1>1 DEF VotesSentBy, VotersBy
<1>3. VotesSentBy(h, t)
    BY <1>0, <1>1, <1>2, EarlierVotes
<1>4. h <= bestJustified[v]
    BY <1>1, <1>3 DEF JustifiedDeadline
<1> QED BY <1>0, <1>4 DEF Heights

(**************************************************************************)
(* The initial state                                                      *)
(**************************************************************************)

THEOREM InitIndInv == Init => IndInv
<1> SUFFICES ASSUME Init
             PROVE  IndInv
    OBVIOUS
<1> USE DEF Init, Heights
<1>1. RecvTypes
    BY DEF RecvTypes
<1>2. FinTimes
    BY DEF FinTimes
<1>3. FinalizedViews
    BY DEF FinalizedViews
<1>4. FinalizedDeadline
    BY DEF FinalizedDeadline
<1>5. JustifiedDeadline
    <2> SUFFICES ASSUME NEW h \in Heights, VotesSentBy(h, now - Delta - 1)
                 PROVE  FALSE
        BY DEF JustifiedDeadline
    <2>1. VotersBy(h, now - Delta - 1) = {}
        BY ConstantFacts DEF VotersBy
    <2> QED BY <2>1, EmptyNotQuorum DEF VotesSentBy
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndInv

(**************************************************************************)
(* The inductive step                                                     *)
(**************************************************************************)

(**************************************************************************)
(* Finalize appends height fin + 1, finalized now, at least FinPeriod     *)
(* after height fin.                                                      *)
(**************************************************************************)
LEMMA FinalizeStep ==
ASSUME IndInv, Finalize
PROVE  IndInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ FinalizedDeadline /\ JustifiedDeadline
    BY DEF IndInv
<1>g. finTime[fin] + FinPeriod <= now
    BY DEF Finalize
<1>u. /\ fin' = fin + 1 /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
      /\ now' = now /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime /\ fVoteTime' = fVoteTime
    BY DEF Finalize
<1>ty. now \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat] /\ bestFinalized \in [HonestValidators -> Nat]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>ty DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>ty, <1>u, <1>g DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u, <1>ty DEF FinalizedViews
<1>4. FinalizedDeadline'
    BY <1>u, <1>ty, <1>i, ConstantFacts DEF FinalizedDeadline
<1>5. JustifiedDeadline'
    BY <1>i, <1>u, <1>ty, JustifiedDeadlineKept DEF VotesGrow, RecvTypes
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndInv

(**************************************************************************)
(* ReceiveFinalized raises the finalized height of one honest validator   *)
(* to a finalized height, and lets it vote now.                           *)
(**************************************************************************)
LEMMA ReceiveFinalizedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW h \in Heights, ReceiveFinalized(v, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ FinalizedDeadline /\ JustifiedDeadline
    BY DEF IndInv
<1>g. bestFinalized[v] < h /\ h <= fin /\ finTime[h] + delta <= now
    BY DEF ReceiveFinalized
<1>u. /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
      /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestJustified' = bestJustified /\ fVoteTime' = fVoteTime
    BY DEF ReceiveFinalized
<1>cv. /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              voteTime'[u][x] = voteTime[u][x] \/ (voteTime[u][x] < 0 /\ voteTime'[u][x] = now)
    BY <1>i, CastVoteFacts DEF ReceiveFinalized
<1>ty. bestFinalized \in [HonestValidators -> Nat]
    BY <1>i DEF RecvTypes
<1>bf. \A w \in HonestValidators : /\ bestFinalized'[w] \in Nat
                                   /\ bestFinalized[w] <= bestFinalized'[w] /\ bestFinalized'[w] <= fin
    BY <1>i, <1>g, <1>u, <1>ty DEF FinalizedViews
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>cv DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>g, <1>u, <1>ty DEF FinalizedViews
<1>4. FinalizedDeadline'
    BY <1>i, <1>u, <1>bf, <1>ty DEF FinalizedDeadline
<1>5. JustifiedDeadline'
    BY <1>i, <1>u, <1>cv, JustifiedDeadlineKept DEF VotesGrow, RecvTypes
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndInv

(**************************************************************************)
(* ReceiveJustified raises the justified height of one honest validator,  *)
(* and lets it vote now.                                                  *)
(**************************************************************************)
LEMMA ReceiveJustifiedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW h \in Heights, ReceiveJustified(v, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ FinalizedDeadline /\ JustifiedDeadline
    BY DEF IndInv
<1>g. bestJustified[v] < h
    BY DEF ReceiveJustified
<1>u. /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
      /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestFinalized' = bestFinalized /\ fVoteTime' = fVoteTime
    BY DEF ReceiveJustified
<1>cv. /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              voteTime'[u][x] = voteTime[u][x] \/ (voteTime[u][x] < 0 /\ voteTime'[u][x] = now)
    BY <1>i, CastVoteFacts DEF ReceiveJustified
<1>ty. bestJustified \in [HonestValidators -> Nat]
    BY <1>i DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u, <1>cv DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u DEF FinalizedViews
<1>4. FinalizedDeadline'
    BY <1>i, <1>u DEF FinalizedDeadline
<1>5. JustifiedDeadline'
    BY <1>i, <1>g, <1>u, <1>cv, <1>ty, JustifiedDeadlineKept DEF VotesGrow
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndInv

(**************************************************************************)
(* Tick advances time by one; its guards give the two deadlines at the    *)
(* new time.                                                              *)
(**************************************************************************)
LEMMA TickStep ==
ASSUME IndInv, Tick
PROVE  IndInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ FinalizedDeadline /\ JustifiedDeadline
    BY DEF IndInv
<1>g. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
    BY DEF Tick
<1>g2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
    BY DEF Tick
<1>u. /\ now' = now + 1 /\ fin' = fin /\ finTime' = finTime /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime /\ fVoteTime' = fVoteTime
    BY DEF Tick
<1>ty. now \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat] /\ Delta \in Nat
    BY <1>i, ConstantFacts DEF RecvTypes
<1>1. RecvTypes'
    BY <1>i, <1>u DEF RecvTypes
<1>2. FinTimes'
    BY <1>i, <1>u, <1>ty DEF FinTimes
<1>3. FinalizedViews'
    BY <1>i, <1>u, <1>ty, ConstantFacts DEF FinalizedViews, RecvTypes
<1>4. FinalizedDeadline'
    BY <1>u, <1>ty, <1>g DEF FinalizedDeadline
<1>5. JustifiedDeadline'
    <2> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, VotesSentBy(h, now - Delta - 1)'
                 PROVE  h <= bestJustified'[v]
        BY DEF JustifiedDeadline
    <2>1. VotesSentBy(h, now - Delta)
        BY <1>u, <1>ty DEF VotesSentBy, VotersBy
    <2> QED BY <2>1, <1>g2, <1>u
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndInv

(**************************************************************************)
(* A faulty vote is cast now.                                             *)
(**************************************************************************)
LEMMA FaultyVoteStep ==
ASSUME IndInv, NEW f \in FaultyValidators, NEW h \in Heights, FaultyVote(f, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. RecvTypes /\ FinTimes /\ FinalizedViews /\ FinalizedDeadline /\ JustifiedDeadline
    BY DEF IndInv
<1>g. fVoteTime[f][h] < 0
    BY DEF FaultyVote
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
<1>4. FinalizedDeadline'
    BY <1>i, <1>u DEF FinalizedDeadline
<1>5. JustifiedDeadline'
    BY <1>i, <1>g, <1>u, <1>ty, JustifiedDeadlineKept DEF VotesGrow, RecvTypes
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF IndInv

(**************************************************************************)
(* A step that changes no variable preserves the invariant.               *)
(**************************************************************************)
LEMMA StutterStep ==
ASSUME IndInv, UNCHANGED vars
PROVE  IndInv'
BY DEF vars, IndInv, RecvTypes, FinTimes, FinalizedViews, FinalizedDeadline, JustifiedDeadline, VotesSentBy, VotersBy

(**************************************************************************)
(* Every step of Next, and every stuttering step, preserves IndInv.       *)
(**************************************************************************)
THEOREM IndInvStep == IndInv /\ [Next]_vars => IndInv'
<1> SUFFICES ASSUME IndInv, [Next]_vars
             PROVE  IndInv'
    OBVIOUS
<1>1. CASE Finalize
    BY <1>1, FinalizeStep
<1>2. CASE Tick
    BY <1>2, TickStep
<1>3. CASE \E v \in HonestValidators, h \in Heights : ReceiveFinalized(v, h)
    BY <1>3, ReceiveFinalizedStep
<1>4. CASE \E v \in HonestValidators, h \in Heights : ReceiveJustified(v, h)
    BY <1>4, ReceiveJustifiedStep
<1>5. CASE \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
    BY <1>5, FaultyVoteStep
<1>6. CASE UNCHANGED vars
    BY <1>6, StutterStep
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF Next, EnvNext, HonestNext, FaultyNext

(**************************************************************************)
(* IndInv holds in every state of every behavior of Spec.                 *)
(**************************************************************************)
THEOREM IndInvTheorem == Spec => []IndInv
<1>1. Init => IndInv
    BY InitIndInv
<1>2. IndInv /\ [Next]_vars => IndInv'
    BY IndInvStep
<1> QED BY <1>1, <1>2, PTL DEF Spec

(**************************************************************************)
(* The bound on received blocks                                           *)
(**************************************************************************)

(**************************************************************************)
(* A receivable height lies at most $Gamma$ above the finalized height of *)
(* every honest validator: the heights in between were finalized at most  *)
(* $Delta$ but at least $delta$ ago, and fewer than $Gamma + 1$ of them   *)
(* fit in that span.                                                      *)
(**************************************************************************)
LEMMA ReceiveBoundStep ==
ASSUME RecvTypes, FinTimes, FinalizedDeadline,
       NEW v \in HonestValidators, NEW h \in 0..fin, finTime[h] + delta <= now
PROVE  h - bestFinalized[v] <= Gamma
<1>0. /\ FinPeriod \in Nat /\ Gamma \in Nat /\ Gamma >= 1 /\ FinPeriod * Gamma > Delta - delta
      /\ delta \in Nat /\ Delta \in Nat
    BY ConstantFacts, GammaFacts
<1> SUFFICES ASSUME h - bestFinalized[v] > Gamma
             PROVE  FALSE
    BY <1>0 DEF RecvTypes, Heights
<1> DEFINE f == bestFinalized[v]
<1>1. f \in Nat
    BY DEF RecvTypes, Heights
<1>2. f + 1 <= fin /\ f + 1 + Gamma <= h /\ h <= fin /\ f + 1 \in Nat
    BY <1>0, <1>1 DEF RecvTypes, Heights
<1>3. finTime[f + 1] + FinPeriod * Gamma <= finTime[h]
    BY <1>0, <1>2, SpacingAtLeast
<1>4. f + 1 \in 0..fin /\ ~(f + 1 <= f)
    BY <1>1, <1>2
<1>5. ~(finTime[f + 1] + Delta < now)
    BY <1>4 DEF FinalizedDeadline, f
<1>6. finTime[f + 1] \in Nat /\ finTime[h] \in Nat /\ now \in Nat
    BY DEF RecvTypes, Heights
<1> DEFINE a == finTime[f + 1]
           b == finTime[h]
           x == FinPeriod * Gamma
<1> HIDE DEF a, b, x, f
<1>7. a + x <= b /\ ~(a + Delta < now) /\ b + delta <= now /\ x > Delta - delta
    BY <1>0, <1>3, <1>5 DEF a, b, x
<1>8. a \in Nat /\ b \in Nat /\ x \in Int
    BY <1>0, <1>6 DEF a, b, x
<1> QED BY <1>0, <1>6, <1>7, <1>8

(**************************************************************************)
(* The invariant implies the bound in every state.                        *)
(**************************************************************************)
LEMMA ReceiveBoundFromInv == IndInv => ReceiveBound(Gamma)
BY ReceiveBoundStep DEF ReceiveBound, IndInv

(**************************************************************************)
(* In every state of every behavior of Spec, every receivable height lies *)
(* at most Gamma above the finalized height of every honest validator.    *)
(**************************************************************************)
THEOREM ReceiveBoundTheorem == Spec => []ReceiveBound(Gamma)
BY IndInvTheorem, ReceiveBoundFromInv, PTL

(**************************************************************************)
(* The finalized height of an honest validator is genesis or receivable,  *)
(* so it lies at most Gamma above the finalized height of every honest    *)
(* validator.                                                             *)
(**************************************************************************)
LEMMA FinalizedSpreadFromInv == IndInv => FinalizedSpread(Gamma)
<1> SUFFICES ASSUME IndInv, NEW v1 \in HonestValidators, NEW v2 \in HonestValidators
             PROVE  bestFinalized[v1] - bestFinalized[v2] <= Gamma
    BY DEF FinalizedSpread
<1>0. Gamma \in Nat /\ bestFinalized[v1] \in Nat /\ bestFinalized[v2] \in Nat /\ bestFinalized[v1] <= fin
    BY GammaFacts DEF IndInv, RecvTypes, FinalizedViews, Heights
<1>1. CASE bestFinalized[v1] = 0
    BY <1>0, <1>1
<1>2. CASE finTime[bestFinalized[v1]] + delta <= now
    BY <1>0, <1>2, ReceiveBoundStep DEF IndInv
<1> QED BY <1>1, <1>2 DEF IndInv, FinalizedViews

(**************************************************************************)
(* In every state of every behavior of Spec, the finalized heights of two *)
(* honest validators differ by at most Gamma.                             *)
(**************************************************************************)
THEOREM FinalizedSpreadTheorem == Spec => []FinalizedSpread(Gamma)
BY IndInvTheorem, FinalizedSpreadFromInv, PTL

(**************************************************************************)
(* Received justifications                                                *)
(**************************************************************************)

(**************************************************************************)
(* The invariant implies the deadline for justifications in every state.  *)
(**************************************************************************)
LEMMA JustifiedWithinFromInv == IndInv => JustifiedWithin(Delta)
BY DEF IndInv, JustifiedDeadline, JustifiedWithin

(**************************************************************************)
(* In every state of every behavior of Spec, every height whose           *)
(* justification proof has been complete for more than Delta is at or     *)
(* below the justified height of every honest validator: once the clock   *)
(* has passed that time, every honest validator holds the justified       *)
(* height or a higher one.                                                *)
(**************************************************************************)
THEOREM JustifiedWithinTheorem == Spec => []JustifiedWithin(Delta)
BY IndInvTheorem, JustifiedWithinFromInv, PTL

=============================================================================