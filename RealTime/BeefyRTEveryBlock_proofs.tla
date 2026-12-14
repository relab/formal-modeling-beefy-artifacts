-------------------- MODULE BeefyRTEveryBlock_proofs ------------------------
(**************************************************************************)
(* TLAPS proof that voting on every block bounds the lag of the           *)
(* justification layer by AlphaStar = MaxFin(2 Delta - delta + 1), the    *)
(* largest number of heights finalized in a closed time span of length    *)
(* 2 Delta - delta.                                                       *)
(*                                                                        *)
(* A height $x$ that becomes receivable at time $t$ was finalized at $t   *)
(* - delta$; the height AlphaStar below it was finalized at least         *)
(* $FinPeriod \cdot AlphaStar > 2 Delta - delta$ earlier, hence at or     *)
(* before $t - 1 - 2 Delta$. Every honest validator received it, and so   *)
(* voted for it, by $t - 1 - Delta$, so its justification proof is        *)
(* overdue at $t - 1$ and every honest validator holds it or a higher     *)
(* height.                                                                *)
(**************************************************************************)
EXTENDS BeefyRTEveryBlock, TLAPS, NaturalsInduction

(**************************************************************************)
(* The inductive invariant                                                *)
(**************************************************************************)

(**************************************************************************)
(* Finalization times: genesis at time 0, no height finalized in the      *)
(* future, and consecutive finalizations at least FinPeriod apart.        *)
(**************************************************************************)
FinTimes ==
    /\ finTime[0] = 0
    /\ \A h \in 0..fin : finTime[h] <= now
    /\ \A h \in 0..fin : h + 1 <= fin => finTime[h] + FinPeriod <= finTime[h + 1]

(**************************************************************************)
(* The votes of an honest validator are exactly the heights up to its     *)
(* finalized height, each sent when it received that height: at least     *)
(* delta and at most Delta after the height was finalized.                *)
(**************************************************************************)
VotedView ==
    \A v \in HonestValidators :
        /\ bestFinalized[v] <= fin
        /\ voteTime[v][0] = 0
        /\ \A h \in Heights : voteTime[v][h] >= 0 <=> h <= bestFinalized[v]
        /\ \A h \in Heights : voteTime[v][h] <= now
        /\ \A h \in 1..bestFinalized[v] :
               /\ finTime[h] + delta <= voteTime[v][h]
               /\ voteTime[v][h] <= finTime[h] + Delta

(**************************************************************************)
(* Every finalized height whose maximum delay has passed is received.     *)
(**************************************************************************)
FinalizedDeadline ==
    \A v \in HonestValidators : \A h \in 0..fin :
        finTime[h] + Delta < now => h <= bestFinalized[v]

(**************************************************************************)
(* Every receivable height lies at most AlphaStar above the justified     *)
(* height of every honest validator.                                      *)
(**************************************************************************)
Frontier ==
    \A w \in HonestValidators : \A h \in 0..fin :
        finTime[h] + delta <= now => h - bestJustified[w] <= AlphaStar

(**************************************************************************)
(* The justified height of every honest validator is at most its          *)
(* finalized height.                                                      *)
(**************************************************************************)
JustifiedBelowFinalized ==
    \A v \in HonestValidators : bestJustified[v] <= bestFinalized[v]

IndInv ==
    /\ TypeOK
    /\ FinTimes
    /\ VotedView
    /\ FinalizedDeadline
    /\ Frontier
    /\ JustifiedBelowFinalized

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
(* AlphaStar is a positive natural number, and AlphaStar finalizations    *)
(* take longer than $2 Delta - delta$: $FinPeriod \cdot AlphaStar \geq 2  *)
(* Delta - delta + 1$.                                                    *)
(**************************************************************************)
LEMMA AlphaStarFacts ==
    /\ AlphaStar \in Nat
    /\ AlphaStar >= 1
    /\ FinPeriod * AlphaStar >= 2 * Delta - delta + 1
<1>1. 2 * Delta - delta + 1 \in Nat
    BY ConstantFacts
<1> QED BY ConstantFacts, <1>1, MaxFinFacts DEF AlphaStar

(**************************************************************************)
(* Gamma is a positive natural number, and Gamma finalizations take       *)
(* longer than Delta - delta.                                             *)
(**************************************************************************)
LEMMA GammaFacts == Gamma \in Nat /\ Gamma >= 1 /\ FinPeriod * Gamma > Delta - delta
<1>1. Delta - delta + 1 \in Nat
    BY ConstantFacts
<1> QED BY ConstantFacts, <1>1, MaxFinFacts DEF Gamma

(**************************************************************************)
(* Timing facts that follow from the invariant in a single state          *)
(**************************************************************************)

(**************************************************************************)
(* Finalizations $n$ heights apart are at least $n \cdot FinPeriod$ apart *)
(* in time, by induction on $n$.                                          *)
(**************************************************************************)
LEMMA Spacing ==
ASSUME TypeOK, FinTimes
PROVE  \A n \in Nat : \A h \in Nat : h + n <= fin =>
           finTime[h] + FinPeriod * n <= finTime[h + n]
<1>0. FinPeriod \in Nat /\ fin \in Nat /\ finTime \in [Nat -> Nat]
    BY ConstantFacts DEF TypeOK, Heights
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
        BY <1>0 DEF FinTimes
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
(* If $h_1 + n \leq h_2$, the finalization of $h_2$ is at least           *)
(* $n \cdot FinPeriod$ after that of $h_1$.                               *)
(**************************************************************************)
LEMMA SpacingAtLeast ==
ASSUME TypeOK, FinTimes, NEW h1 \in Nat, NEW h2 \in Nat, NEW n \in Nat,
       h1 + n <= h2, h2 <= fin
PROVE  finTime[h1] + FinPeriod * n <= finTime[h2]
<1>0. FinPeriod \in Nat /\ finTime \in [Nat -> Nat]
    BY ConstantFacts DEF TypeOK, Heights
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
(* Finalization times do not decrease along the chain.                    *)
(**************************************************************************)
LEMMA FinTimeMono ==
ASSUME TypeOK, FinTimes, NEW h1 \in Nat, NEW h2 \in Nat, h1 <= h2, h2 <= fin
PROVE  finTime[h1] <= finTime[h2]
<1>1. finTime[h1] + FinPeriod * 0 <= finTime[h2]
    BY SpacingAtLeast
<1> QED BY <1>1, ConstantFacts DEF TypeOK, Heights

(**************************************************************************)
(* A positive finalized height of an honest validator was receivable: it  *)
(* was finalized at least $delta$ before $v$ voted for it.                *)
(**************************************************************************)
LEMMA FinalizedReceivable ==
ASSUME TypeOK, VotedView, NEW v \in HonestValidators, bestFinalized[v] >= 1
PROVE  finTime[bestFinalized[v]] + delta <= now
<1>0. /\ bestFinalized[v] \in Nat /\ finTime[bestFinalized[v]] \in Nat
      /\ voteTime[v][bestFinalized[v]] \in Int /\ now \in Nat
    BY DEF TypeOK, Heights
<1>1. finTime[bestFinalized[v]] + delta <= voteTime[v][bestFinalized[v]] /\ voteTime[v][bestFinalized[v]] <= now
    BY <1>0 DEF VotedView, Heights
<1> QED BY <1>0, <1>1, ConstantFacts

(**************************************************************************)
(* The initial state                                                      *)
(**************************************************************************)

THEOREM InitIndInv == Init => IndInv
<1> SUFFICES ASSUME Init
             PROVE  IndInv
    OBVIOUS
<1> USE DEF Init, Heights
<1>1. TypeOK
    BY DEF TypeOK
<1>2. FinTimes
    BY DEF FinTimes
<1>3. VotedView
    BY DEF VotedView
<1>4. FinalizedDeadline
    BY DEF FinalizedDeadline
<1>5. Frontier
    BY AlphaStarFacts DEF Frontier
<1>6. JustifiedBelowFinalized
    BY DEF JustifiedBelowFinalized
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF IndInv

(**************************************************************************)
(* The inductive step                                                     *)
(**************************************************************************)

(**************************************************************************)
(* Finalize adds height fin + 1 at the current time; it is not receivable *)
(* yet, so no conjunct about receivable heights changes.                  *)
(**************************************************************************)
LEMMA FinalizeStep ==
ASSUME IndInv, Finalize
PROVE  IndInv'
<1> USE DEF Heights
<1>i. TypeOK /\ FinTimes /\ VotedView /\ FinalizedDeadline /\ Frontier /\ JustifiedBelowFinalized
    BY DEF IndInv
<1>0. delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat
    BY ConstantFacts
<1>u. /\ fin' = fin + 1 /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
      /\ now' = now /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime
      /\ finTime[fin] + FinPeriod <= now
    BY DEF Finalize
<1>a. now \in Nat /\ fin \in Nat /\ finTime \in [Heights -> Nat] /\ bestFinalized \in [HonestValidators -> Heights]
    BY <1>i DEF TypeOK
<1>1. TypeOK'
    BY <1>i DEF TypeOK, Finalize
<1>2. FinTimes'
    BY <1>a, <1>i, <1>u DEF FinTimes
<1>3. VotedView'
    BY <1>a, <1>i, <1>u DEF VotedView
<1>4. FinalizedDeadline'
    BY <1>0, <1>a, <1>u, <1>i DEF FinalizedDeadline
<1>5. Frontier'
    BY <1>0, <1>a, <1>u, <1>i DEF Frontier
<1>6. JustifiedBelowFinalized'
    BY <1>i, <1>u DEF JustifiedBelowFinalized
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF IndInv

(**************************************************************************)
(* EveryBlockReceiveFinalized(v, h) raises $v$'s finalized view to $h$    *)
(* and votes for every height in between, now, which lies between delta   *)
(* and Delta after their finalization by the guard and FinalizedDeadline. *)
(**************************************************************************)
LEMMA ReceiveFinalizedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW h \in Heights,
       EveryBlockReceiveFinalized(v, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. TypeOK /\ FinTimes /\ VotedView /\ FinalizedDeadline /\ Frontier /\ JustifiedBelowFinalized
    BY DEF IndInv
<1>0. delta \in Nat /\ delta >= 1 /\ Delta \in Nat
    BY ConstantFacts
<1>g. bestFinalized[v] < h /\ h <= fin /\ finTime[h] + delta <= now
    BY DEF EveryBlockReceiveFinalized
<1>u. /\ now' = now /\ fin' = fin /\ finTime' = finTime /\ bestJustified' = bestJustified
      /\ UNCHANGED <<fVoteTime, fTime, jTime, jVal>>
    BY DEF EveryBlockReceiveFinalized
<1>ty. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Heights -> Nat]
       /\ bestFinalized \in [HonestValidators -> Nat]
       /\ bestJustified \in [HonestValidators -> Nat]
       /\ voteTime \in [HonestValidators -> [Heights -> Int]]
       /\ activeRounds \in [HonestValidators -> SUBSET Heights]
       /\ h \in Nat
    BY <1>i DEF TypeOK
<1> DEFINE F0 == bestFinalized[v]
<1>bf. /\ bestFinalized'[v] = h
       /\ \A w \in HonestValidators \ {v} : bestFinalized'[w] = bestFinalized[w]
       /\ bestFinalized' \in [HonestValidators -> Nat]
    BY <1>ty DEF EveryBlockReceiveFinalized
<1>vt. /\ \A x \in Heights : voteTime'[v][x] = IF F0 < x /\ x <= h THEN now ELSE voteTime[v][x]
       /\ \A w \in HonestValidators \ {v} : voteTime'[w] = voteTime[w]
       /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
    BY <1>ty DEF EveryBlockReceiveFinalized
<1>1. TypeOK'
    <2>0. activeRounds' = [activeRounds EXCEPT ![v] = activeRounds[v] \cup (bestFinalized[v] + 1)..h]
        BY DEF EveryBlockReceiveFinalized
    <2>1. activeRounds' \in [HonestValidators -> SUBSET Heights]
        BY <2>0, <1>ty
    <2> QED BY <2>1, <1>i, <1>u, <1>bf, <1>vt DEF TypeOK
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. VotedView'
    <2> SUFFICES ASSUME NEW w \in HonestValidators
                 PROVE  /\ bestFinalized'[w] <= fin'
                        /\ voteTime'[w][0] = 0
                        /\ \A x \in Heights : voteTime'[w][x] >= 0 <=> x <= bestFinalized'[w]
                        /\ \A x \in Heights : voteTime'[w][x] <= now'
                        /\ \A x \in 1..bestFinalized'[w] :
                               /\ finTime'[x] + delta <= voteTime'[w][x]
                               /\ voteTime'[w][x] <= finTime'[x] + Delta
        BY DEF VotedView
    <2>1. CASE w /= v
        BY <2>1, <1>bf, <1>vt, <1>i, <1>u DEF VotedView
    <2>2. CASE w = v
        <3>1. /\ F0 <= fin
              /\ voteTime[v][0] = 0
              /\ \A x \in Heights : (voteTime[v][x] >= 0 <=> x <= F0)
              /\ \A x \in Heights : voteTime[v][x] <= now
              /\ \A x \in 1..F0 : finTime[x] + delta <= voteTime[v][x] /\ voteTime[v][x] <= finTime[x] + Delta
            BY <1>i DEF VotedView
        <3>2. \A x \in Heights : F0 < x /\ x <= h =>
                  finTime[x] + delta <= now /\ now <= finTime[x] + Delta
            <4> SUFFICES ASSUME NEW x \in Heights, F0 < x, x <= h
                         PROVE  finTime[x] + delta <= now /\ now <= finTime[x] + Delta
                OBVIOUS
            <4>1. finTime[x] <= finTime[h]
                BY <1>i, <1>g, <1>ty, FinTimeMono
            <4>2. ~(finTime[x] + Delta < now)
                BY <1>i, <1>g, <1>ty DEF FinalizedDeadline
            <4> QED BY <4>1, <4>2, <1>g, <1>ty, <1>0
        <3>3. bestFinalized'[v] <= fin'
            BY <1>bf, <1>g, <1>u
        <3>4. voteTime'[v][0] = 0
            BY <3>1, <1>vt, <1>ty
        <3>5. \A x \in Heights : voteTime'[v][x] >= 0 <=> x <= bestFinalized'[v]
            <4> SUFFICES ASSUME NEW x \in Heights
                         PROVE  voteTime'[v][x] >= 0 <=> x <= bestFinalized'[v]
                OBVIOUS
            <4>1. voteTime'[v][x] = IF F0 < x /\ x <= h THEN now ELSE voteTime[v][x]
                BY <1>vt
            <4>2. voteTime[v][x] \in Int /\ F0 \in Nat /\ (voteTime[v][x] >= 0 <=> x <= F0)
                BY <3>1, <1>ty
            <4> QED BY <4>1, <4>2, <1>bf, <1>g, <1>ty
        <3>6. \A x \in Heights : voteTime'[v][x] <= now'
            BY <3>1, <1>vt, <1>u, <1>ty
        <3>7. \A x \in 1..bestFinalized'[v] :
                  finTime'[x] + delta <= voteTime'[v][x] /\ voteTime'[v][x] <= finTime'[x] + Delta
            BY <3>1, <3>2, <1>vt, <1>bf, <1>u, <1>ty
        <3> QED BY <2>2, <3>3, <3>4, <3>5, <3>6, <3>7
    <2> QED BY <2>1, <2>2
<1>4. FinalizedDeadline'
    BY <1>i, <1>u, <1>bf, <1>g, <1>ty DEF FinalizedDeadline
<1>5. Frontier'
    BY <1>i, <1>u DEF Frontier
<1>6. JustifiedBelowFinalized'
    BY <1>i, <1>bf, <1>u, <1>ty, <1>g DEF JustifiedBelowFinalized
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF IndInv

(**************************************************************************)
(* EveryBlockReceiveJustified(v, h) only raises $v$'s justified height.   *)
(**************************************************************************)
LEMMA ReceiveJustifiedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW h \in Heights,
       EveryBlockReceiveJustified(v, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. TypeOK /\ FinTimes /\ VotedView /\ FinalizedDeadline /\ Frontier /\ JustifiedBelowFinalized
    BY DEF IndInv
<1>g. bestJustified[v] < h /\ h <= bestFinalized[v]
    BY DEF EveryBlockReceiveJustified
<1>u. /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestFinalized' = bestFinalized /\ voteTime' = voteTime
    BY DEF EveryBlockReceiveJustified
<1>ty. /\ bestJustified \in [HonestValidators -> Nat] /\ bestFinalized \in [HonestValidators -> Nat]
       /\ h \in Nat /\ AlphaStar \in Nat
    BY <1>i, AlphaStarFacts DEF TypeOK
<1>bj. /\ bestJustified'[v] = h
       /\ \A w \in HonestValidators \ {v} : bestJustified'[w] = bestJustified[w]
       /\ \A w \in HonestValidators : bestJustified[w] <= bestJustified'[w]
       /\ bestJustified' \in [HonestValidators -> Nat]
    BY <1>ty, <1>g DEF EveryBlockReceiveJustified
<1>1. TypeOK'
    BY <1>i DEF TypeOK, EveryBlockReceiveJustified
<1>2. FinTimes'
    BY <1>i, <1>u DEF FinTimes
<1>3. VotedView'
    BY <1>i, <1>u DEF VotedView
<1>4. FinalizedDeadline'
    BY <1>i, <1>u DEF FinalizedDeadline
<1>5. Frontier'
    BY <1>i, <1>u, <1>bj, <1>ty DEF Frontier, TypeOK
<1>6. JustifiedBelowFinalized'
    BY <1>i, <1>bj, <1>u, <1>g DEF JustifiedBelowFinalized
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF IndInv

(**************************************************************************)
(* Tick advances time by one. A height $x$ receivable after the step lies *)
(* at most AlphaStar above every justified height: the height $y$         *)
(* AlphaStar below it was finalized by now - 2 Delta (AlphaStarFacts), so *)
(* every honest validator voted for it by now - Delta, and the guard of   *)
(* Tick says that every honest validator holds $y$ or a higher height.    *)
(**************************************************************************)
LEMMA TickStep ==
ASSUME IndInv, Tick
PROVE  IndInv'
<1> USE DEF Heights
<1>i. TypeOK /\ FinTimes /\ VotedView /\ FinalizedDeadline /\ Frontier /\ JustifiedBelowFinalized
    BY DEF IndInv
<1>0. delta \in Nat /\ Delta \in Nat /\ FinPeriod \in Nat /\ AlphaStar \in Nat
    BY ConstantFacts, AlphaStarFacts
<1>0n. FinPeriod * AlphaStar >= 2 * Delta - delta + 1
    BY AlphaStarFacts
<1>g1. \A u \in HonestValidators : \A y \in 0..fin :
           finTime[y] + Delta <= now => y <= bestFinalized[u]
    BY DEF Tick
<1>g2. \A u \in HonestValidators : \A y \in Heights :
           VotesSentBy(y, now - Delta) => y <= bestJustified[u]
    BY DEF Tick
<1>u. /\ now' = now + 1
      /\ fin' = fin /\ finTime' = finTime /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ voteTime' = voteTime
    BY DEF Tick
<1>ty. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Heights -> Nat]
       /\ bestJustified \in [HonestValidators -> Nat]
       /\ voteTime \in [HonestValidators -> [Heights -> Int]]
    BY <1>i DEF TypeOK
<1>1. TypeOK'
    BY <1>i DEF TypeOK, Tick
<1>2. FinTimes'
    BY <1>i, <1>u, <1>ty DEF FinTimes
<1>3. VotedView'
    BY <1>i, <1>u, <1>ty DEF VotedView
<1>4. FinalizedDeadline'
    BY <1>u, <1>ty, <1>0, <1>g1 DEF FinalizedDeadline
<1>5. Frontier'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW x \in 0..fin,
                        finTime[x] + delta <= now + 1
                 PROVE  x - bestJustified[w] <= AlphaStar
        BY <1>u DEF Frontier
    <2>0. x \in Nat /\ finTime[x] \in Nat /\ bestJustified[w] \in Nat
        BY <1>ty
    <2>1. CASE x >= AlphaStar
        <3> DEFINE y == x - AlphaStar
        <3>1. y \in 0..fin /\ y \in Nat /\ y + AlphaStar <= x /\ finTime[y] \in Nat
            BY <2>1, <1>0, <1>ty
        <3>2. finTime[y] <= now - 2 * Delta
            <4>1. finTime[y] + FinPeriod * AlphaStar <= finTime[x]
                BY <3>1, <1>i, <1>0, <2>0, SpacingAtLeast
            <4> QED BY <4>1, <3>1, <1>0, <1>0n, <1>ty, <2>0
        <3>3. \A u \in HonestValidators : 0 <= voteTime[u][y] /\ voteTime[u][y] <= now - Delta
            BY <3>1, <3>2, <1>ty, <1>0, <1>g1, <1>i DEF VotedView
        <3>4. VotesSentBy(y, now - Delta)
            BY <3>3, QuorumAssumption DEF VotersBy, Validators, VotesSentBy
        <3>5. y <= bestJustified[w]
            BY <3>1, <3>4, <1>g2
        <3> QED BY <3>5, <2>0, <1>0
    <2> QED BY <2>1, <2>0, <1>0
<1>6. JustifiedBelowFinalized'
    BY <1>i, <1>u DEF JustifiedBelowFinalized
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF IndInv

(**************************************************************************)
(* A vote of a faulty validator changes only fVoteTime, which the         *)
(* invariant does not mention.                                            *)
(**************************************************************************)
LEMMA FaultyVoteStep ==
ASSUME IndInv, NEW f \in FaultyValidators, NEW h \in Heights, FaultyVote(f, h)
PROVE  IndInv'
<1>1. TypeOK'
    BY DEF IndInv, TypeOK, FaultyVote
<1> QED BY <1>1 DEF IndInv, FaultyVote, FinTimes, VotedView, FinalizedDeadline, Frontier, JustifiedBelowFinalized

(**************************************************************************)
(* A step that changes no variable preserves the invariant.               *)
(**************************************************************************)
LEMMA StutterStep ==
ASSUME IndInv, UNCHANGED vars
PROVE  IndInv'
BY DEF vars, IndInv, TypeOK, FinTimes, VotedView, FinalizedDeadline, Frontier, JustifiedBelowFinalized

(**************************************************************************)
(* Every step of EveryBlockNext, and every stuttering step, preserves     *)
(* IndInv.                                                                *)
(**************************************************************************)
THEOREM IndInvStep == IndInv /\ [EveryBlockNext]_vars => IndInv'
<1> SUFFICES ASSUME IndInv, [EveryBlockNext]_vars
             PROVE  IndInv'
    OBVIOUS
<1>1. CASE Finalize
    BY <1>1, FinalizeStep
<1>2. CASE Tick
    BY <1>2, TickStep
<1>3. CASE \E v \in HonestValidators, h \in Heights : EveryBlockReceiveFinalized(v, h)
    BY <1>3, ReceiveFinalizedStep
<1>4. CASE \E v \in HonestValidators, h \in Heights : EveryBlockReceiveJustified(v, h)
    BY <1>4, ReceiveJustifiedStep
<1>5. CASE \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)
    BY <1>5, FaultyVoteStep
<1>6. CASE UNCHANGED vars
    BY <1>6, StutterStep
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF EveryBlockNext, EnvNext, EveryBlockHonestNext, FaultyNext

(**************************************************************************)
(* IndInv holds in every state of every behavior of EveryBlockSpec.       *)
(**************************************************************************)
THEOREM IndInvTheorem == EveryBlockSpec => []IndInv
<1>1. Init => IndInv
    BY InitIndInv
<1>2. IndInv /\ [EveryBlockNext]_vars => IndInv'
    BY IndInvStep
<1> QED BY <1>1, <1>2, PTL DEF EveryBlockSpec

(**************************************************************************)
(* The invariant bounds the lag: the finalized height of an honest        *)
(* validator was receivable when it voted for it, so it is at most        *)
(* AlphaStar above every justified height (Frontier).                     *)
(**************************************************************************)
LEMMA LagFromInv == IndInv => LagBound(AlphaStar)
<1> SUFFICES ASSUME IndInv, NEW v1 \in HonestValidators, NEW v2 \in HonestValidators
             PROVE  bestFinalized[v1] - bestJustified[v2] <= AlphaStar
    BY DEF LagBound
<1>0. AlphaStar \in Nat /\ bestFinalized[v1] \in Nat /\ bestJustified[v2] \in Nat /\ bestFinalized[v1] <= fin
    BY AlphaStarFacts DEF IndInv, TypeOK, VotedView, Heights
<1>1. CASE bestFinalized[v1] = 0
    BY <1>0, <1>1
<1>2. CASE bestFinalized[v1] >= 1
    <2>1. finTime[bestFinalized[v1]] + delta <= now
        BY <1>2, FinalizedReceivable DEF IndInv
    <2> QED BY <1>0, <2>1 DEF IndInv, Frontier
<1> QED BY <1>0, <1>1, <1>2

(**************************************************************************)
(* Voting on every block keeps the lag of the justification layer at most *)
(* AlphaStar in every state of every behavior.                            *)
(**************************************************************************)
THEOREM LagTheorem == EveryBlockSpec => []LagBound(AlphaStar)
BY IndInvTheorem, LagFromInv, PTL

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
ASSUME TypeOK, FinTimes, FinalizedDeadline,
       NEW v \in HonestValidators, NEW h \in 0..fin, finTime[h] + delta <= now
PROVE  h - bestFinalized[v] <= Gamma
<1>0. /\ FinPeriod \in Nat /\ Gamma \in Nat /\ Gamma >= 1 /\ delta \in Nat /\ Delta \in Nat
    BY ConstantFacts, GammaFacts
<1>np. FinPeriod * Gamma > Delta - delta
    BY GammaFacts
<1>t. bestFinalized[v] \in Nat /\ fin \in Nat /\ now \in Nat /\ finTime \in [Nat -> Nat]
    BY DEF TypeOK, Heights
<1> SUFFICES ASSUME h - bestFinalized[v] > Gamma
             PROVE  FALSE
    BY <1>0, <1>t
<1> DEFINE f == bestFinalized[v]
<1>1. f \in Nat
    BY <1>t
<1>2. f + 1 <= fin /\ f + 1 + Gamma <= h /\ h <= fin /\ f + 1 \in Nat
    BY <1>0, <1>1, <1>t
<1>3. finTime[f + 1] + FinPeriod * Gamma <= finTime[h]
    BY <1>0, <1>2, SpacingAtLeast
<1>4. f + 1 \in 0..fin /\ ~(f + 1 <= f)
    BY <1>1, <1>2
<1>5. ~(finTime[f + 1] + Delta < now)
    BY <1>4 DEF FinalizedDeadline, f
<1>6. finTime[f + 1] \in Nat /\ finTime[h] \in Nat /\ now \in Nat
    BY <1>2, <1>t
<1> DEFINE a == finTime[f + 1]
           b == finTime[h]
           x == FinPeriod * Gamma
<1> HIDE DEF a, b, x, f
<1>7. a + x <= b /\ ~(a + Delta < now) /\ b + delta <= now /\ x > Delta - delta
    BY <1>np, <1>3, <1>5 DEF a, b, x
<1>8. a \in Nat /\ b \in Nat /\ x \in Int
    BY <1>0, <1>6 DEF a, b, x
<1> QED BY <1>0, <1>6, <1>7, <1>8

(**************************************************************************)
(* The invariant implies the bound on received blocks in every state.     *)
(**************************************************************************)
LEMMA ReceiveBoundFromInv == IndInv => ReceiveBound(Gamma)
BY ReceiveBoundStep DEF ReceiveBound, IndInv

(**************************************************************************)
(* In every state of every behavior of EveryBlockSpec, every receivable   *)
(* height lies at most Gamma above the finalized height of every honest   *)
(* validator.                                                             *)
(**************************************************************************)
THEOREM ReceiveBoundTheorem == EveryBlockSpec => []ReceiveBound(Gamma)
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
    BY GammaFacts DEF IndInv, TypeOK, VotedView, Heights
<1>1. CASE bestFinalized[v1] = 0
    BY <1>0, <1>1
<1>2. CASE bestFinalized[v1] >= 1
    <2>1. finTime[bestFinalized[v1]] + delta <= now
        BY <1>2, FinalizedReceivable DEF IndInv
    <2> QED BY <1>0, <2>1, ReceiveBoundStep DEF IndInv
<1> QED BY <1>0, <1>1, <1>2

(**************************************************************************)
(* In every state of every behavior of EveryBlockSpec, the finalized      *)
(* heights of two honest validators differ by at most Gamma.              *)
(**************************************************************************)
THEOREM FinalizedSpreadTheorem == EveryBlockSpec => []FinalizedSpread(Gamma)
BY IndInvTheorem, FinalizedSpreadFromInv, PTL

=============================================================================
