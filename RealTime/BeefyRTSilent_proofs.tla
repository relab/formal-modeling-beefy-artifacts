-------------------- MODULE BeefyRTSilent_proofs ----------------------------
(**************************************************************************)
(* TLAPS proof that IndInv (BeefyRTSilent_inductive.tla) is an inductive  *)
(* invariant of the real-time model with silent faulty validators         *)
(* (SilentSpec), and hence that the lag of the justification layer is     *)
(* bounded by Alpha. With faulty votes (Spec), the bound does not hold in *)
(* general (MC_FaultyVoteLag.tla).                                        *)
(**************************************************************************)
EXTENDS BeefyRTSilent_inductive, TLAPS, NaturalsInduction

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
    /\ K \in Nat /\ K >= 1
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
(* The jump of the round selection for a gap $g \geq 1$ is between        *)
(* $g / 2$ and $g$: a validator votes at least halfway between its        *)
(* justified and its finalized height, and at most at the latter.         *)
(**************************************************************************)
LEMMA JumpBounds ==
ASSUME NEW g \in Nat, g >= 1
PROVE  /\ Jump(g) \in Nat
       /\ 1 <= Jump(g)
       /\ Jump(g) <= g
       /\ 2 * Jump(g) >= g
BY NextPowerOfTwoBounds DEF Jump

(**************************************************************************)
(* If $w$ is a power of two, every $m$ with $w / 2 < m \leq w$ has        *)
(* $p(m) = w$. By strong induction on $w$: $p(w) = w \geq 2$ makes $w$    *)
(* even with $p(w / 2) = w / 2$, and $p(m) = 2 p((m + 1) \div 2)$ with    *)
(* $w / 4 < (m + 1) \div 2 \leq w / 2$.                                   *)
(**************************************************************************)
LEMMA NextPowerOfTwoWindow ==
\A w \in Nat : w >= 1 /\ NextPowerOfTwo[w] = w =>
    \A m \in Nat : w < 2 * m /\ m <= w => NextPowerOfTwo[m] = w
<1> DEFINE Q(w) == w >= 1 /\ NextPowerOfTwo[w] = w =>
                   \A m \in Nat : w < 2 * m /\ m <= w => NextPowerOfTwo[m] = w
<1>1. ASSUME NEW w \in Nat, \A u \in 0 .. (w - 1) : Q(u)
      PROVE  Q(w)
    <2> SUFFICES ASSUME w >= 1, NextPowerOfTwo[w] = w,
                        NEW m \in Nat, w < 2 * m, m <= w
                 PROVE  NextPowerOfTwo[m] = w
        OBVIOUS
    <2>1. CASE w >= 2
        <3> DEFINE u == (w + 1) \div 2
        <3>1. NextPowerOfTwo[w] = 2 * NextPowerOfTwo[u]
            BY <2>1, NextPowerOfTwoDef
        <3>2. NextPowerOfTwo[u] \in Nat
            BY NextPowerOfTwoBounds
        <3>3. w = 2 * u
            BY <3>1, <3>2
        <3>4. NextPowerOfTwo[u] = u
            BY <3>1, <3>2
        <3>5. u \in 0 .. (w - 1) /\ u >= 1
            BY <3>3
        <3>6. Q(u)
            BY <1>1, <3>5
        <3>7. m >= 2
            BY <2>1
        <3> DEFINE mm == (m + 1) \div 2
        <3>8. mm \in Nat /\ u < 2 * mm /\ mm <= u
            BY <3>3, <3>7
        <3>9. NextPowerOfTwo[mm] = u
            BY <3>4, <3>6, <3>8
        <3>10. NextPowerOfTwo[m] = 2 * NextPowerOfTwo[mm]
            BY <3>7, NextPowerOfTwoDef
        <3> QED BY <3>3, <3>9, <3>10
    <2> QED BY <2>1
<1>2. \A w \in Nat : Q(w)
    <2> HIDE DEF Q
    <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

(**************************************************************************)
(* NextPowerOfTwo returns a power of two: applying it again changes       *)
(* nothing. By strong induction, using $p(2y) = 2 p(y)$ for $y \geq 1$.   *)
(**************************************************************************)
LEMMA NextPowerOfTwoIdem ==
\A x \in Nat : NextPowerOfTwo[NextPowerOfTwo[x]] = NextPowerOfTwo[x]
<1> DEFINE Q(x) == NextPowerOfTwo[NextPowerOfTwo[x]] = NextPowerOfTwo[x]
<1>1. ASSUME NEW x \in Nat, \A m \in 0 .. (x - 1) : Q(m)
      PROVE  Q(x)
    <2>1. CASE x <= 1
        BY <2>1, NextPowerOfTwoDef
    <2>2. CASE ~(x <= 1)
        <3> DEFINE m == (x + 1) \div 2
                   y == NextPowerOfTwo[m]
        <3>1. m \in 0 .. (x - 1)
            BY <2>2
        <3>2. y \in Nat /\ y >= 1
            BY NextPowerOfTwoBounds
        <3>3. NextPowerOfTwo[x] = 2 * y
            BY <2>2, NextPowerOfTwoDef
        <3>4. 2 * y \in Nat /\ ~(2 * y <= 1) /\ (2 * y + 1) \div 2 = y
            BY <3>2
        <3>5. NextPowerOfTwo[2 * y] = 2 * NextPowerOfTwo[y]
            BY <3>4, NextPowerOfTwoDef
        <3>6. NextPowerOfTwo[y] = y
            BY <1>1, <3>1
        <3> QED BY <3>3, <3>5, <3>6
    <2> QED BY <2>1, <2>2
<1>2. \A x \in Nat : Q(x)
    BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

(**************************************************************************)
(* The arithmetic facts about the numbers defined in                      *)
(* BeefyRTSilent_inductive.tla that the proof of the invariant uses. They *)
(* hold for all delays and all K, so the lag bound is unconditional.      *)
(**************************************************************************)
LEMMA BoundsFacts ==
    /\ {Alpha, Rho, Eta, Omega, Gamma, AlphaStar, MaxFin(Delta), MaxFin(2 * Delta)} \subseteq Nat
    /\ Gamma >= 1
    /\ FinPeriod * Gamma > Delta - delta
    /\ 2 * Rho + 1 >= Alpha + Gamma
    /\ FinPeriod * MaxFin(Delta) >= Delta
    /\ Eta >= Rho + MaxFin(Delta)
    /\ Omega >= 1
    /\ NextPowerOfTwo[Omega] = Omega
    /\ Omega >= Gamma
    /\ 2 * Omega >= Eta
    /\ FinPeriod * AlphaStar >= 2 * Delta + 1 - delta
    /\ Alpha >= AlphaStar + Omega
    /\ FinPeriod * MaxFin(2 * Delta) >= 2 * Delta
    /\ Alpha >= MaxFin(2 * Delta) + Rho
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ delta <= Delta
      /\ FinPeriod \in Nat /\ FinPeriod >= 1
    BY ConstantFacts
<1>1. Gamma \in Nat /\ Gamma >= 1 /\ FinPeriod * Gamma > Delta - delta
    <2>1. Delta - delta + 1 \in Nat
        BY <1>0
    <2> QED BY <1>0, <2>1, MaxFinFacts DEF Gamma
<1>2. AlphaStar \in Nat /\ FinPeriod * AlphaStar >= 2 * Delta + 1 - delta
    <2>1. 2 * Delta + 1 - delta \in Nat
        BY <1>0
    <2> QED BY <1>0, <2>1, MaxFinFacts DEF AlphaStar
<1>3. MaxFin(Delta) \in Nat /\ FinPeriod * MaxFin(Delta) >= Delta
    BY <1>0, MaxFinFacts
<1>4. MaxFin(2 * Delta) \in Nat /\ FinPeriod * MaxFin(2 * Delta) >= 2 * Delta
    <2>1. 2 * Delta \in Nat
        BY <1>0
    <2> QED BY <1>0, <2>1, MaxFinFacts
<1>n. Gamma \in Nat /\ Gamma >= 1 /\ AlphaStar \in Nat /\ MaxFin(Delta) \in Nat /\ MaxFin(2 * Delta) \in Nat
    BY <1>1, <1>2, <1>3, <1>4
<1> USE <1>0, <1>n
<1> DEFINE y1 == (AlphaStar + Gamma + 2 * MaxFin(Delta) + 1) \div 3
           y2 == (MaxFin(2 * Delta) + Gamma + MaxFin(Delta)) \div 2
           X == Max(Gamma, Max(y1, y2))
<1>5. /\ y1 \in Nat /\ y2 \in Nat /\ 3 * y1 >= AlphaStar + Gamma + 2 * MaxFin(Delta) - 1
      /\ 2 * y2 >= MaxFin(2 * Delta) + Gamma + MaxFin(Delta) - 1
    OBVIOUS
<1>6. X \in Nat /\ X >= Gamma /\ X >= y1 /\ X >= y2
    BY DEF Max
<1>7. Omega \in Nat /\ Omega >= X /\ NextPowerOfTwo[Omega] = Omega
    BY <1>6, NextPowerOfTwoBounds, NextPowerOfTwoIdem DEF Omega
<1> HIDE DEF y1, y2, X
<1>8. /\ Omega >= 1 /\ Omega >= Gamma /\ 3 * Omega >= AlphaStar + Gamma + 2 * MaxFin(Delta) - 1
      /\ 2 * Omega >= MaxFin(2 * Delta) + Gamma + MaxFin(Delta) - 1
    BY <1>5, <1>6, <1>7
<1>9. /\ Alpha \in Nat /\ Alpha >= AlphaStar + Omega /\ Alpha >= 2 * MaxFin(2 * Delta) + Gamma - 1
      /\ (Alpha = AlphaStar + Omega \/ Alpha = 2 * MaxFin(2 * Delta) + Gamma - 1)
    BY <1>7 DEF Alpha, Max
<1>10. Rho \in Nat /\ 2 * Rho <= Alpha + Gamma /\ Alpha + Gamma <= 2 * Rho + 1
    BY <1>9 DEF Rho
<1>11. Alpha >= MaxFin(2 * Delta) + Rho
    BY <1>9, <1>10
<1>12. Eta \in Nat /\ Eta = Rho + MaxFin(Delta)
    BY <1>10 DEF Eta
<1>13. 2 * Omega >= Eta
    BY <1>7, <1>8, <1>10, <1>12, <1>9
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

(**************************************************************************)
(* A gap in the window $(Omega, 2 Omega]$ makes the round selection jump  *)
(* by exactly $Omega$.                                                    *)
(**************************************************************************)
LEMMA JumpWindow ==
ASSUME NEW g \in Nat, Omega < g, g <= 2 * Omega
PROVE  Jump(g) = Omega
BY BoundsFacts, NextPowerOfTwoWindow DEF Jump

(**************************************************************************)
(* Timing facts that follow from the invariant in a single state          *)
(**************************************************************************)

(**************************************************************************)
(* The types of the variables, value by value.                            *)
(**************************************************************************)
LEMMA TypeFacts ==
ASSUME TypeOK
PROVE  /\ now \in Nat /\ fin \in Nat
       /\ \A y \in Heights : finTime[y] \in Nat
       /\ \A u \in HonestValidators :
              bestFinalized[u] \in Nat /\ bestJustified[u] \in Nat /\ activeRounds[u] \subseteq Heights
       /\ \A u \in HonestValidators, y \in Heights :
              /\ voteTime[u][y] \in Int /\ fTime[u][y] \in Int
              /\ jTime[u][y] \in Int /\ jVal[u][y] \in Nat
BY DEF TypeOK, Heights

(**************************************************************************)
(* Consecutive finalizations are at least FinPeriod apart.                *)
(**************************************************************************)
LEMMA SpacingStep ==
ASSUME TypeOK, FinTimes, NEW h \in Nat, h + 1 <= fin
PROVE  finTime[h] + FinPeriod <= finTime[h + 1]
BY DEF TypeOK, Heights, FinTimes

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
        BY SpacingStep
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
(* A receivable height lies at most $Gamma$ above the finalized height of *)
(* every honest validator: the heights in between were finalized at most  *)
(* $Delta$ but at least $delta$ ago, and fewer than $Gamma + 1$ of them   *)
(* fit in that span.                                                      *)
(**************************************************************************)
LEMMA ReceiveJump ==
ASSUME TypeOK, FinTimes, FinalizedView, FinalizedDeadline,
       NEW v \in HonestValidators, NEW h \in 0..fin, finTime[h] + delta <= now
PROVE  h - bestFinalized[v] <= Gamma
<1>0. FinPeriod \in Nat /\ Gamma \in Nat /\ Gamma >= 1 /\ delta \in Nat /\ Delta \in Nat
    BY ConstantFacts, BoundsFacts
<1> USE <1>0
<1>0n. FinPeriod * Gamma > Delta - delta
    BY BoundsFacts
<1> SUFFICES ASSUME h - bestFinalized[v] > Gamma
             PROVE  FALSE
    BY DEF TypeOK, Heights
<1> DEFINE f == bestFinalized[v]
<1>1. f \in Nat
    BY DEF TypeOK, Heights
<1>2. f + 1 <= fin /\ f + 1 + Gamma <= h /\ h <= fin /\ f + 1 \in Nat
    BY <1>1, TypeFacts
<1>3. finTime[f + 1] + FinPeriod * Gamma <= finTime[h]
    BY <1>2, SpacingAtLeast
<1>4. f + 1 \in 0..fin /\ ~(f + 1 <= f)
    BY <1>1, <1>2
<1>5. ~(finTime[f + 1] + Delta < now)
    BY <1>4 DEF FinalizedDeadline, f
<1>6. finTime[f + 1] \in Nat /\ finTime[h] \in Nat /\ now \in Nat
    <2>1. h \in Heights /\ f + 1 \in Heights
        BY <1>2 DEF Heights
    <2> QED BY <2>1, TypeFacts
<1> DEFINE a == finTime[f + 1]
           b == finTime[h]
           x == FinPeriod * Gamma
<1> HIDE DEF a, b, x, f
<1>7. a + x <= b /\ ~(a + Delta < now) /\ b + delta <= now /\ x > Delta - delta
    BY <1>0n, <1>3, <1>5 DEF a, b, x
<1>8. a \in Nat /\ b \in Nat /\ x \in Int
    BY <1>6 DEF a, b, x
<1> QED BY <1>6, <1>7, <1>8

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
(* The finalized height of an honest validator, if it is not genesis, is  *)
(* receivable: the validator received it at least $delta$ after it was    *)
(* finalized.                                                             *)
(**************************************************************************)
LEMMA FinalizedReceivable ==
ASSUME TypeOK, FinalizedView, NEW v \in HonestValidators, bestFinalized[v] >= 1
PROVE  finTime[bestFinalized[v]] + delta <= now
<1>0. /\ bestFinalized[v] \in Nat /\ finTime[bestFinalized[v]] \in Nat
      /\ fTime[v][bestFinalized[v]] \in Int /\ now \in Nat
    BY DEF TypeOK, Heights
<1>1. finTime[bestFinalized[v]] + delta <= fTime[v][bestFinalized[v]] /\ fTime[v][bestFinalized[v]] <= now
    BY <1>0 DEF FinalizedView, Heights
<1> QED BY <1>0, <1>1, ConstantFacts

(**************************************************************************)
(* The effect of castVote: it changes at most the vote of $v$ for the     *)
(* selected round, from -1 to now, records that vote if $j < f$, and adds *)
(* the round to the active rounds.                                        *)
(**************************************************************************)
LEMMA CastVoteFacts ==
ASSUME TypeOK, VoteTimes, NEW v \in HonestValidators, NEW j \in Heights,
       NEW f \in Heights, NEW rounds \in SUBSET Heights,
       castVote(v, j, f, rounds)
PROVE  /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ activeRounds' \in [HonestValidators -> SUBSET Heights]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ /\ u = v /\ j < f /\ x = Round(j, f)
                 /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ j < f => Round(j, f) \in Heights
       /\ j < f => /\ voteTime'[v][Round(j, f)] >= 0
                   /\ voteTime'[v][Round(j, f)] <= now
       /\ \A u \in HonestValidators \ {v} : activeRounds'[u] = activeRounds[u]
       /\ activeRounds'[v] = IF j < f THEN rounds \cup {Round(j, f)} ELSE rounds
<1>0. /\ now \in Nat /\ voteTime \in [HonestValidators -> [Heights -> Int]]
      /\ activeRounds \in [HonestValidators -> SUBSET Heights]
    BY DEF TypeOK
<1>1. CASE j < f
    BY <1>0, JumpBounds DEF Heights, Round, castVote, VoteTimes
<1>2. CASE ~(j < f)
    BY <1>2, <1>0 DEF castVote
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* Every set of honest validators that contains a quorum is a quorum.     *)
(**************************************************************************)
LEMMA QuorumSuperset ==
ASSUME NEW Q \in Quorums, NEW S \in SUBSET HonestValidators, Q \subseteq S
PROVE  S \in Quorums
BY QuorumAssumption DEF Validators

(**************************************************************************)
(* With silent faulty validators, the justification proof of $h$ is       *)
(* complete by time $t$ iff the honest validators that voted for $h$ by   *)
(* then form a quorum: the faulty validators voted only for genesis, at   *)
(* time 0, when every honest validator voted for it too, and the empty    *)
(* set is not a quorum.                                                   *)
(**************************************************************************)
LEMMA SilentVotesSentBy ==
ASSUME TypeOK, VoteTimes, FaultySilent, NEW h \in Heights, NEW t \in Int
PROVE  VotesSentBy(h, t) <=> HonestVotesSentBy(h, t)
BY QuorumAssumption DEF Heights, VotersBy, HonestVotersBy, FaultySilent, VotesSentBy, HonestVotesSentBy, VoteTimes, Validators

(**************************************************************************)
(* A vote step keeps every completed justification proof, and a proof     *)
(* complete in the next state by a time before now was complete before.   *)
(**************************************************************************)
LEMMA VotesSentByStep ==
ASSUME TypeOK, now \in Nat,
       \A u \in HonestValidators : \A x \in Heights :
           \/ voteTime'[u][x] = voteTime[u][x]
           \/ voteTime[u][x] < 0 /\ voteTime'[u][x] = now,
       NEW h \in Heights, NEW t \in Int
PROVE  /\ HonestVotesSentBy(h, t) => HonestVotesSentBy(h, t)'
       /\ t < now /\ HonestVotesSentBy(h, t)' => HonestVotesSentBy(h, t)
<1>0. \A u \in HonestValidators : voteTime[u][h] \in Int
    BY DEF TypeOK
<1>1. HonestVotersBy(h, t) \subseteq HonestVotersBy(h, t)'
    BY <1>0 DEF HonestVotersBy
<1>2. t < now => HonestVotersBy(h, t)' \subseteq HonestVotersBy(h, t)
    BY DEF HonestVotersBy
<1>3. HonestVotersBy(h, t) \in SUBSET HonestValidators /\ HonestVotersBy(h, t)' \in SUBSET HonestValidators
    BY DEF HonestVotersBy
<1> QED BY <1>1, <1>2, <1>3, QuorumSuperset DEF HonestVotesSentBy

(**************************************************************************)
(* A completed justification proof stays complete at later times.         *)
(**************************************************************************)
LEMMA VotesSentByMono ==
ASSUME NEW h, NEW t1 \in Int, NEW t2 \in Int, t1 <= t2, HonestVotesSentBy(h, t1),
       \A u \in HonestValidators : voteTime[u][h] \in Int
PROVE  HonestVotesSentBy(h, t2)
BY QuorumSuperset DEF HonestVotersBy, HonestVotesSentBy

(**************************************************************************)
(* If every honest validator voted for $h$ by time $t$, the justification *)
(* proof of $h$ is complete by $t$, since the honest validators form a    *)
(* quorum.                                                                *)
(**************************************************************************)
LEMMA VotesSentByAll ==
ASSUME NEW h, NEW t, \A u \in HonestValidators : 0 <= voteTime[u][h] /\ voteTime[u][h] <= t
PROVE  HonestVotesSentBy(h, t)
BY QuorumAssumption DEF HonestVotersBy, HonestVotesSentBy

(**************************************************************************)
(* A complete justification proof contains the vote of an honest          *)
(* validator, since two quorums, here the same one twice, intersect in an *)
(* honest validator.                                                      *)
(**************************************************************************)
LEMMA VotesSentByWitness ==
ASSUME NEW h, NEW t, HonestVotesSentBy(h, t)
PROVE  \E u \in HonestValidators : 0 <= voteTime[u][h] /\ voteTime[u][h] <= t
BY QuorumAssumption DEF HonestVotesSentBy, HonestVotersBy

(**************************************************************************)
(* If the justification proof of $h$ is complete by $t2$ but not by $t1$, *)
(* some honest validator voted for $h$ after $t1$ and by $t2$: otherwise  *)
(* the voters by $t2$ would be voters by $t1$.                            *)
(**************************************************************************)
LEMMA VotesSentByLate ==
ASSUME NEW h, NEW t1 \in Int, NEW t2 \in Int, HonestVotesSentBy(h, t2), ~HonestVotesSentBy(h, t1),
       \A u \in HonestValidators : voteTime[u][h] \in Int
PROVE  \E u \in HonestValidators : 0 <= voteTime[u][h] /\ t1 < voteTime[u][h] /\ voteTime[u][h] <= t2
BY QuorumSuperset DEF HonestVotersBy, HonestVotesSentBy

(**************************************************************************)
(* HonestVotesSentBy with the vote times as an argument, so that a step   *)
(* proof can state it for voteTime' without priming the height and time.  *)
(**************************************************************************)
QuorumVoted(vt, h, t) == {u \in HonestValidators : 0 <= vt[u][h] /\ vt[u][h] <= t} \in Quorums

(**************************************************************************)
(* A proof complete for the vote times $vt1$ is complete for $vt2$ if     *)
(* every vote that counts for it under $vt1$ is the same under $vt2$.     *)
(**************************************************************************)
LEMMA QuorumVotedKeep ==
ASSUME NEW vt1, NEW vt2, NEW h, NEW t, QuorumVoted(vt1, h, t),
       \A u \in HonestValidators : 0 <= vt1[u][h] /\ vt1[u][h] <= t => vt2[u][h] = vt1[u][h]
PROVE  QuorumVoted(vt2, h, t)
BY QuorumSuperset DEF QuorumVoted

(**************************************************************************)
(* A vote for $j$ sent at most $s$ before time $T$ bounds the heights     *)
(* receivable at $T$: each lies at most $Rho + n$ above $j$ if $n \cdot   *)
(* FinPeriod \geq s$, since the height $n$ below it was receivable when   *)
(* the vote was sent.                                                     *)
(**************************************************************************)
LEMMA VoteGap ==
ASSUME TypeOK, FinTimes, VoteLag,
       NEW u0 \in HonestValidators, NEW j \in Heights, NEW x \in 0..fin,
       NEW n \in Nat, NEW T \in Int, NEW s \in Int,
       voteTime[u0][j] >= 0, finTime[x] + delta <= T,
       T <= voteTime[u0][j] + s, s <= FinPeriod * n
PROVE  x - j <= Rho + n
<1>0. /\ FinPeriod \in Nat /\ delta \in Nat /\ Rho \in Nat
      /\ fin \in Nat /\ j \in Nat /\ voteTime[u0][j] \in Int
    BY ConstantFacts, BoundsFacts DEF TypeOK, Heights
<1>1. CASE x >= n
    <2> DEFINE y == x - n
    <2>1. y \in 0..fin /\ y + n <= x /\ y \in Nat
        BY <1>0, <1>1
    <2>2. finTime[y] + FinPeriod * n <= finTime[x]
        BY <2>1, SpacingAtLeast
    <2>3. finTime[y] \in Nat /\ finTime[x] \in Nat
        BY <2>1 DEF TypeOK, Heights
    <2> DEFINE a == finTime[y]
               b == finTime[x]
               p == FinPeriod * n
               vt == voteTime[u0][j]
    <2> HIDE DEF a, b, p, vt, y
    <2>4. a + p <= b /\ b + delta <= T /\ T <= vt + s /\ s <= p
        BY <2>2 DEF a, b, p, vt
    <2>5. a \in Nat /\ b \in Nat /\ p \in Int /\ vt \in Int
        BY <1>0, <2>3 DEF a, b, p, vt
    <2>6. finTime[y] + delta <= voteTime[u0][j]
        BY <1>0, <2>4, <2>5 DEF a, vt
    <2>7. y - j <= Rho
        BY <2>1, <2>6 DEF VoteLag
    <2> QED BY <2>7, <1>0 DEF y
<1> QED BY <1>1, <1>0

(**************************************************************************)
(* A vote cast now, by a validator whose views are at least $j$ and $f$,  *)
(* in round $Round(j, f)$, lies at most Rho below every receivable        *)
(* height: the round is at least halfway from $j$ to $f$, every           *)
(* receivable height is at most Alpha above $j$ (Frontier) and at most    *)
(* $Gamma$ above $f$ (ReceiveJump).                                       *)
(**************************************************************************)
LEMMA NewVoteLag ==
ASSUME TypeOK, FinTimes, FinalizedView, FinalizedDeadline, Frontier,
       NEW v \in HonestValidators, NEW j \in Heights, NEW f \in Heights,
       j < f, bestJustified[v] <= j, bestFinalized[v] <= f,
       NEW x \in 0..fin, finTime[x] + delta <= now
PROVE  x - Round(j, f) <= Rho
<1>0. /\ Alpha \in Nat /\ Rho \in Nat /\ Gamma \in Nat /\ 2 * Rho + 1 >= Alpha + Gamma
    BY BoundsFacts
<1>1. x - bestJustified[v] <= Alpha
    BY DEF Frontier
<1>2. x - bestFinalized[v] <= Gamma
    BY ReceiveJump
<1>3. Jump(f - j) \in Nat /\ 2 * Jump(f - j) >= f - j
    BY JumpBounds DEF Heights
<1>4. bestJustified[v] \in Nat /\ bestFinalized[v] \in Nat /\ x \in Nat /\ j \in Nat /\ f \in Nat
    BY DEF TypeOK, Heights
<1> DEFINE g == Jump(f - j)
<1> HIDE DEF g
<1>5. 2 * (x - (j + g)) <= Alpha + Gamma
    BY <1>0, <1>1, <1>2, <1>3, <1>4 DEF g
<1> QED BY <1>0, <1>3, <1>4, <1>5 DEF Round, g

(**************************************************************************)
(* A step that leaves the finalized chain unchanged and changes at most   *)
(* the vote of $v$ for $Round(j, f)$, to now, keeps every vote within Rho *)
(* of the heights receivable when it was sent (NewVoteLag).               *)
(**************************************************************************)
LEMMA VoteLagStep ==
ASSUME TypeOK, FinTimes, FinalizedView, FinalizedDeadline, Frontier, VoteLag,
       NEW v \in HonestValidators, NEW j \in Heights, NEW f \in Heights,
       bestJustified[v] <= j, bestFinalized[v] <= f, fin' = fin, finTime' = finTime,
       \A u \in HonestValidators : \A x \in Heights :
           \/ voteTime'[u][x] = voteTime[u][x]
           \/ /\ u = v /\ j < f /\ x = Round(j, f)
              /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
PROVE  VoteLag'
<1> SUFFICES ASSUME NEW u \in HonestValidators, NEW r \in Heights, NEW x \in 0..fin',
                    voteTime'[u][r] >= 0, finTime'[x] + delta <= voteTime'[u][r]
             PROVE  x - r <= Rho
    BY DEF VoteLag
<1>1. CASE voteTime'[u][r] = voteTime[u][r]
    BY <1>1 DEF VoteLag
<1>2. CASE voteTime'[u][r] /= voteTime[u][r]
    <2>1. u = v /\ j < f /\ r = Round(j, f) /\ voteTime'[u][r] = now
        BY <1>2
    <2>2. x - Round(j, f) <= Rho
        BY <2>1, NewVoteLag
    <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* When a validator can take the justified height $h$, its finalized      *)
(* height is at most Eta above $h$: the justification proof of $h$ was    *)
(* not complete by now - Delta - 1 (JustifiedDeadline), so some vote for  *)
(* $h$ was sent at most Delta ago (VotesSentByLate), and every height     *)
(* receivable now lies at most Rho + MaxFin(Delta) above it (VoteGap).    *)
(**************************************************************************)
LEMMA StartGap ==
ASSUME TypeOK, FinTimes, FinalizedView, JustifiedDeadline, VoteLag,
       NEW v \in HonestValidators, NEW h \in Heights,
       bestJustified[v] < h, h <= bestFinalized[v], HonestVotesSentBy(h, now - delta)
PROVE  bestFinalized[v] - h <= Eta
<1> USE DEF Heights
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ Rho \in Nat /\ MaxFin(Delta) \in Nat
      /\ Eta \in Nat /\ FinPeriod * MaxFin(Delta) >= Delta /\ Eta >= Rho + MaxFin(Delta)
    BY ConstantFacts, BoundsFacts
<1>ty. /\ now \in Nat /\ fin \in Nat /\ bestFinalized[v] \in Nat /\ bestJustified[v] \in Nat
       /\ finTime \in [Nat -> Nat] /\ fTime[v] \in [Nat -> Int]
       /\ \A u \in HonestValidators, y \in Heights : voteTime[u][y] \in Int
    BY DEF TypeOK
<1> DEFINE F0 == bestFinalized[v]
<1>1. ~HonestVotesSentBy(h, now - Delta - 1)
    <2>1. HonestVotesSentBy(h, now - Delta - 1) => h <= bestJustified[v]
        BY DEF JustifiedDeadline
    <2> QED BY <2>1, <1>ty
<1>2. PICK u0 \in HonestValidators :
          0 <= voteTime[u0][h] /\ now - Delta - 1 < voteTime[u0][h] /\ voteTime[u0][h] <= now - delta
    BY <1>0, <1>ty, <1>1, VotesSentByLate
<1>3. voteTime[u0][h] >= 0 /\ now <= voteTime[u0][h] + Delta /\ voteTime[u0][h] \in Int
    BY <1>0, <1>ty, <1>2
<1>4. F0 >= 1 /\ F0 \in 0..fin /\ finTime[F0] + delta <= now
    <2>1. F0 >= 1 /\ F0 <= fin
        BY <1>ty DEF FinalizedView
    <2>2. finTime[F0] + delta <= fTime[v][F0] /\ fTime[v][F0] <= now
        <3>1. F0 \in 1..bestFinalized[v] /\ F0 \in Heights
            BY <1>ty, <2>1
        <3> QED BY <3>1 DEF FinalizedView
    <2>3. finTime[F0] \in Nat /\ fTime[v][F0] \in Int
        BY <1>ty, <2>1
    <2> QED BY <1>0, <1>ty, <2>1, <2>2, <2>3
<1>5. F0 - h <= Rho + MaxFin(Delta)
    BY <1>0, <1>ty, <1>3, <1>4, VoteGap
<1> QED BY <1>0, <1>ty, <1>5

(**************************************************************************)
(* The initial state                                                      *)
(**************************************************************************)

(**************************************************************************)
(* The initial state satisfies the inductive invariant: only genesis is   *)
(* finalized, received, and voted, all at time 0, and nothing is          *)
(* receivable yet, since every message takes at least delta >= 1.         *)
(**************************************************************************)
THEOREM InitIndInv == Init => IndInv
<1> SUFFICES ASSUME Init
             PROVE  IndInv
    OBVIOUS
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat /\ Alpha \in Nat
      /\ Rho \in Nat /\ Eta \in Nat /\ Omega \in Nat /\ Omega >= 1
    BY ConstantFacts, BoundsFacts
<1> USE DEF Init
<1>1. TypeOK
    BY DEF TypeOK, Heights
<1>2. FinTimes
    BY DEF FinTimes, Heights
<1>3. FinalizedView
    BY DEF FinalizedView, Heights
<1>4. FinalizedDeadline
    BY DEF FinalizedDeadline, Heights
<1>5. JustifiedView
    BY DEF JustifiedView, Heights
<1>6. JustifiedDeadline
    BY VotesSentByWitness DEF JustifiedDeadline, Heights
<1>7. JustifiedTimely
    BY DEF JustifiedTimely
<1>8. VoteTimes
    BY DEF VoteTimes, Heights
<1>9. VoteLag
    BY <1>0 DEF VoteLag, Heights
<1>10. Frontier
    BY <1>0 DEF Frontier, Heights
<1>11. WindowVotes
    BY <1>0 DEF WindowVotes, Heights
<1>12. FaultySilent
    BY DEF Init, FaultySilent
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv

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
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat
    BY ConstantFacts
<1> USE DEF Finalize
<1>t. TypeOK
    BY DEF IndInv
<1>a. now \in Nat /\ fin \in Nat /\ finTime \in [Heights -> Nat]
    BY <1>t DEF TypeOK, Heights
<1> USE <1>a
<1>b. \A h \in 0..fin : finTime'[h] = finTime[h]
    BY DEF Heights
<1>d. \A h \in 0..fin + 1 : h \in 0..fin \/ h = fin + 1
    OBVIOUS
<1>1. TypeOK'
    BY <1>t DEF TypeOK, Heights
<1>2. FinTimes'
    BY <1>b DEF IndInv, FinTimes
<1>3. FinalizedView'
    <2> SUFFICES ASSUME NEW v \in HonestValidators
                 PROVE  /\ bestFinalized'[v] <= fin'
                        /\ fTime'[v][0] = 0
                        /\ \A x \in Heights : fTime'[v][x] >= 0 <=> x <= bestFinalized'[v]
                        /\ \A x \in Heights : fTime'[v][x] <= now'
                        /\ \A x \in 1..bestFinalized'[v] :
                               /\ finTime'[x] + delta <= fTime'[v][x]
                               /\ fTime'[v][x] <= finTime'[x] + Delta
        BY DEF FinalizedView
    <2>1. bestFinalized[v] \in Nat /\ bestFinalized[v] <= fin
        BY DEF IndInv, TypeOK, Heights, FinalizedView
    <2>2. \A x \in 1..bestFinalized[v] : finTime'[x] = finTime[x]
        BY <2>1, <1>b
    <2> QED BY <2>1, <2>2 DEF IndInv, FinalizedView
<1>4. FinalizedDeadline'
    BY <1>0, <1>b DEF FinalizedDeadline, IndInv
<1>5. JustifiedView'
    BY DEF IndInv, JustifiedView, HonestVotesSentBy, HonestVotersBy
<1>6. JustifiedDeadline'
    BY DEF IndInv, JustifiedDeadline, HonestVotesSentBy, HonestVotersBy
<1>7. JustifiedTimely'
    BY DEF IndInv, JustifiedTimely, HonestVotesSentBy, HonestVotersBy
<1>8. VoteTimes'
    BY DEF IndInv, VoteTimes
<1>9. VoteLag'
    <2> SUFFICES ASSUME NEW v \in HonestValidators, NEW r \in Heights, NEW h \in 0..fin',
                        voteTime'[v][r] >= 0, finTime'[h] + delta <= voteTime'[v][r]
                 PROVE  h - r <= Rho
        BY DEF VoteLag
    <2>1. voteTime[v][r] <= now /\ voteTime[v][r] \in Int /\ voteTime' = voteTime
        BY DEF IndInv, VoteTimes, TypeOK, Heights
    <2>2. CASE h = fin + 1
        BY <2>1, <2>2, <1>0
    <2>3. CASE h \in 0..fin
        BY <2>3, <1>b DEF IndInv, VoteLag
    <2> QED BY <2>2, <2>3, <1>d
<1>10. Frontier'
    BY <1>0, <1>b DEF Frontier, IndInv
<1>11. WindowVotes'
    BY DEF IndInv, WindowVotes, LeftTime, Max
<1>12. FaultySilent'
    BY DEF IndInv, FaultySilent, Finalize
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv

(**************************************************************************)
(* ReceiveFinalized(v, h) raises $v$'s finalized view to $h$, records the *)
(* time for the heights in between, and casts a vote. The new vote lies   *)
(* within Rho of the receivable heights (NewVoteLag), and a validator     *)
(* entering the window of its justified height votes for its round, as    *)
(* the jump is at most Gamma (ReceiveJump).                               *)
(**************************************************************************)
LEMMA ReceiveFinalizedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW h \in Heights,
       ReceiveFinalized(v, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. /\ TypeOK /\ FinTimes /\ FinalizedView /\ FinalizedDeadline
      /\ JustifiedView /\ JustifiedDeadline /\ JustifiedTimely /\ VoteTimes
      /\ VoteLag /\ Frontier /\ WindowVotes /\ FaultySilent
    BY DEF IndInv
<1> USE <1>i
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat
      /\ Alpha \in Nat /\ Rho \in Nat /\ Eta \in Nat /\ Omega \in Nat /\ Omega >= 1
      /\ Gamma \in Nat /\ Omega >= Gamma /\ 2 * Omega >= Eta /\ MaxFin(Delta) \in Nat
      /\ FinPeriod * MaxFin(Delta) >= Delta /\ Eta >= Rho + MaxFin(Delta)
    BY ConstantFacts, BoundsFacts
<1>g. /\ bestFinalized[v] < h
      /\ h <= fin
      /\ finTime[h] + delta <= now
    BY DEF ReceiveFinalized
<1>u1. bestFinalized' = [bestFinalized EXCEPT ![v] = h]
    BY DEF ReceiveFinalized
<1>u2. castVote(v, bestJustified[v], h, activeRounds[v])
    BY DEF ReceiveFinalized
<1>u3. fTime' = [fTime EXCEPT ![v] =
                   [x \in Heights |-> IF bestFinalized[v] < x /\ x <= h
                                      THEN now
                                      ELSE fTime[v][x]]]
    BY DEF ReceiveFinalized
<1>u. /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestJustified' = bestJustified /\ jTime' = jTime /\ jVal' = jVal /\ fVoteTime' = fVoteTime
    BY DEF ReceiveFinalized
<1>ty. /\ now \in Nat /\ fin \in Nat /\ h \in Nat
       /\ \A y \in Heights : finTime[y] \in Nat
       /\ \A u \in HonestValidators :
              bestFinalized[u] \in Nat /\ bestJustified[u] \in Nat /\ activeRounds[u] \subseteq Heights
       /\ \A u \in HonestValidators, y \in Heights :
              /\ voteTime[u][y] \in Int /\ fTime[u][y] \in Int
              /\ jTime[u][y] \in Int /\ jVal[u][y] \in Nat
    BY TypeFacts
<1>fty. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Heights -> Nat]
       /\ bestFinalized \in [HonestValidators -> Heights]
       /\ bestJustified \in [HonestValidators -> Heights]
       /\ activeRounds \in [HonestValidators -> SUBSET Heights]
       /\ voteTime \in [HonestValidators -> [Heights -> Int]]
       /\ fTime \in [HonestValidators -> [Heights -> Int]]
       /\ jTime \in [HonestValidators -> [Heights -> Int]]
       /\ jVal \in [HonestValidators -> [Heights -> Heights]]
       /\ h \in Nat
    BY DEF TypeOK, Heights
<1> DEFINE F0 == bestFinalized[v]
           J0 == bestJustified[v]
<1>jf. J0 <= F0 /\ F0 <= fin /\ J0 < h /\ J0 \in Nat /\ F0 \in Nat
    BY <1>g, <1>ty DEF JustifiedView, FinalizedView, Heights
<1>cv. /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ activeRounds' \in [HonestValidators -> SUBSET Heights]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ /\ u = v /\ J0 < h /\ x = Round(J0, h)
                 /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ Round(J0, h) \in Heights
       /\ voteTime'[v][Round(J0, h)] >= 0 /\ voteTime'[v][Round(J0, h)] <= now
       /\ \A u \in HonestValidators \ {v} : activeRounds'[u] = activeRounds[u]
       /\ activeRounds'[v] = activeRounds[v] \cup {Round(J0, h)}
    <2>1. J0 \in Heights /\ h \in Heights /\ activeRounds[v] \in SUBSET Heights
        BY <1>ty
    <2> QED BY <2>1, <1>jf, <1>u2, CastVoteFacts
<1>vt. \A u \in HonestValidators, y \in Heights : voteTime[u][y] \in Int /\ voteTime'[u][y] \in Int
    BY <1>ty, <1>cv
<1>keep. \A u \in HonestValidators, y \in Heights :
            voteTime[u][y] >= 0 => voteTime'[u][y] = voteTime[u][y]
    BY <1>cv, <1>vt
<1>vs. \A x \in Heights, t \in Int :
          /\ HonestVotesSentBy(x, t) => HonestVotesSentBy(x, t)'
          /\ t < now /\ HonestVotesSentBy(x, t)' => HonestVotesSentBy(x, t)
    BY <1>cv, <1>ty, VotesSentByStep
<1>ft. /\ \A x \in Heights : fTime'[v][x] = IF F0 < x /\ x <= h THEN now ELSE fTime[v][x]
       /\ \A w \in HonestValidators \ {v} : fTime'[w] = fTime[w]
       /\ fTime' \in [HonestValidators -> [Heights -> Int]]
    <2>1. fTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
        BY <1>fty
    <2>2. /\ \A x \in Heights : fTime'[v][x] = IF F0 < x /\ x <= h THEN now ELSE fTime[v][x]
          /\ \A w \in HonestValidators \ {v} : fTime'[w] = fTime[w]
        BY <1>u3, <2>1
    <2>3. fTime' \in [HonestValidators -> [Heights -> Int]]
        BY <1>u3, <2>1
    <2> QED BY <2>2, <2>3
<1>bf. /\ bestFinalized'[v] = h
       /\ \A w \in HonestValidators \ {v} : bestFinalized'[w] = bestFinalized[w]
       /\ \A w \in HonestValidators : bestFinalized[w] <= bestFinalized'[w]
       /\ bestFinalized' \in [HonestValidators -> Nat]
    <2>1. bestFinalized'[v] = h
        BY <1>u1, <1>fty
    <2>2. \A w \in HonestValidators \ {v} : bestFinalized'[w] = bestFinalized[w]
        BY <1>u1, <1>fty
    <2>3. bestFinalized' \in [HonestValidators -> Nat]
        BY <1>u1, <1>fty
    <2>4. \A w \in HonestValidators : bestFinalized[w] <= bestFinalized'[w]
        BY <2>1, <2>2, <1>g, <1>ty
    <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>jump. h - F0 <= Gamma
    BY <1>g, ReceiveJump
<1>1. TypeOK'
    BY <1>u, <1>cv, <1>ft, <1>bf DEF TypeOK
<1>2. FinTimes'
    BY <1>u DEF FinTimes
<1>3. FinalizedView'
    <2> SUFFICES ASSUME NEW w \in HonestValidators
                 PROVE  /\ bestFinalized'[w] <= fin'
                        /\ fTime'[w][0] = 0
                        /\ \A x \in Heights : fTime'[w][x] >= 0 <=> x <= bestFinalized'[w]
                        /\ \A x \in Heights : fTime'[w][x] <= now'
                        /\ \A x \in 1..bestFinalized'[w] :
                               /\ finTime'[x] + delta <= fTime'[w][x]
                               /\ fTime'[w][x] <= finTime'[x] + Delta
        BY DEF FinalizedView
    <2>1. CASE w /= v
        BY <2>1, <1>bf, <1>ft, <1>u DEF FinalizedView
    <2>2. CASE w = v
        <3>1. /\ fTime[v][0] = 0
              /\ \A x \in Heights : (fTime[v][x] >= 0 <=> x <= F0)
              /\ \A x \in Heights : fTime[v][x] <= now
              /\ \A x \in 1..F0 : finTime[x] + delta <= fTime[v][x] /\ fTime[v][x] <= finTime[x] + Delta
            BY DEF FinalizedView
        <3>2. \A x \in Heights : F0 < x /\ x <= h =>
                  finTime[x] + delta <= now /\ now <= finTime[x] + Delta
            <4> SUFFICES ASSUME NEW x \in Heights, F0 < x, x <= h
                         PROVE  finTime[x] + delta <= now /\ now <= finTime[x] + Delta
                OBVIOUS
            <4>1. finTime[x] <= finTime[h]
                BY <1>g, FinTimeMono DEF Heights
            <4>2. x \in 0..fin /\ ~(x <= F0)
                <5>0. fin \in Nat
                    BY <1>ty
                <5>1. x \in Nat /\ x <= fin /\ F0 < x
                    BY <5>0, <1>g, <1>jf
                <5> QED BY <5>0, <5>1, <1>jf
            <4>3. ~(finTime[x] + Delta < now)
                BY <4>2 DEF FinalizedDeadline
            <4>4. finTime[x] \in Nat /\ finTime[h] \in Nat /\ now \in Nat
                BY <1>ty
            <4> QED BY <1>0, <1>g, <4>1, <4>3, <4>4
        <3>3. /\ bestFinalized'[v] <= fin' /\ fTime'[v][0] = 0
              /\ \A x \in Heights : fTime'[v][x] <= now'
            BY <3>1, <1>ft, <1>bf, <1>u, <1>g, <1>jf
        <3>4. \A x \in Heights : fTime'[v][x] >= 0 <=> x <= bestFinalized'[v]
            <4> SUFFICES ASSUME NEW x \in Heights
                         PROVE  fTime'[v][x] >= 0 <=> x <= h
                BY <1>bf
            <4>1. now \in Nat /\ fTime[v][x] \in Int
                BY <1>ty
            <4> QED BY <4>1, <3>1, <1>ft, <1>g, <1>jf
        <3>5. \A x \in 1..bestFinalized'[v] :
                  /\ finTime'[x] + delta <= fTime'[v][x]
                  /\ fTime'[v][x] <= finTime'[x] + Delta
            <4> SUFFICES ASSUME NEW x \in 1..h
                         PROVE  /\ finTime[x] + delta <= fTime'[v][x]
                                /\ fTime'[v][x] <= finTime[x] + Delta
                BY <1>bf, <1>u
            <4>1. CASE x <= F0
                <5>1. x \in 1..F0 /\ x \in Heights /\ ~(F0 < x /\ x <= h)
                    BY <4>1, <1>jf
                <5> QED BY <5>1, <3>1, <1>ft
            <4>2. CASE F0 < x
                BY <4>2, <3>2, <1>ft
            <4> QED BY <4>1, <4>2, <1>jf
        <3> QED BY <2>2, <3>3, <3>4, <3>5
    <2> QED BY <2>1, <2>2
<1>4. FinalizedDeadline'
    BY <1>u, <1>bf DEF FinalizedDeadline, TypeOK, Heights
<1>5. JustifiedView'
    <2> SUFFICES ASSUME NEW w \in HonestValidators
                 PROVE  /\ bestJustified'[w] <= bestFinalized'[w]
                        /\ jTime'[w][0] = 0
                        /\ jVal'[w][0] = 0
                        /\ jVal'[w][bestJustified'[w]] = bestJustified'[w]
                        /\ \A x \in Heights : jTime'[w][x] >= 0 <=> x <= bestJustified'[w]
                        /\ \A x \in Heights : jTime'[w][x] <= now'
                        /\ \A x \in 1..bestJustified'[w] :
                               /\ x <= jVal'[w][x]
                               /\ HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
        BY DEF JustifiedView
    <2>1. /\ bestJustified[w] <= bestFinalized[w] /\ bestFinalized[w] <= bestFinalized'[w]
          /\ bestJustified[w] \in Nat /\ bestFinalized'[w] \in Nat /\ bestFinalized[w] \in Nat
        BY <1>bf DEF JustifiedView, TypeOK, Heights
    <2>2. \A x \in 1..bestJustified[w] :
              HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
        <3> SUFFICES ASSUME NEW x \in 1..bestJustified[w]
                     PROVE  HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
            OBVIOUS
        <3>0. \A y \in 1..bestJustified[w] : HonestVotesSentBy(jVal[w][y], jTime[w][y] - delta)
            BY DEF JustifiedView
        <3>1. HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta) /\ jVal[w][x] \in Heights
            BY <3>0, <1>ty
        <3>2. QuorumVoted(voteTime, jVal[w][x], jTime[w][x] - delta)
            BY <3>1 DEF HonestVotesSentBy, HonestVotersBy, QuorumVoted
        <3>3. QuorumVoted(voteTime', jVal[w][x], jTime[w][x] - delta)
            BY <3>1, <3>2, <1>keep, QuorumVotedKeep
        <3> QED BY <3>3, <1>u DEF HonestVotesSentBy, HonestVotersBy, QuorumVoted
    <2>3. /\ jTime[w][0] = 0 /\ jVal[w][0] = 0
          /\ jVal[w][bestJustified[w]] = bestJustified[w]
          /\ \A x \in Heights : jTime[w][x] >= 0 <=> x <= bestJustified[w]
          /\ \A x \in Heights : jTime[w][x] <= now
          /\ \A x \in 1..bestJustified[w] : x <= jVal[w][x]
        BY DEF JustifiedView
    <2>4. /\ bestJustified'[w] = bestJustified[w] /\ jTime'[w] = jTime[w] /\ jVal'[w] = jVal[w]
          /\ now' = now
        BY <1>u
    <2>5. bestJustified'[w] <= bestFinalized'[w]
        BY <1>u, <2>1
    <2>6. jTime'[w][0] = 0 /\ jVal'[w][0] = 0 /\ jVal'[w][bestJustified'[w]] = bestJustified'[w]
        BY <2>3, <2>4
    <2>7. \A x \in Heights : jTime'[w][x] >= 0 <=> x <= bestJustified'[w]
        BY <2>3, <2>4
    <2>8. \A x \in Heights : jTime'[w][x] <= now'
        BY <2>3, <2>4
    <2>9. \A x \in 1..bestJustified'[w] :
              /\ x <= jVal'[w][x]
              /\ HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
        BY <2>2, <2>3, <2>4
    <2> QED BY <2>5, <2>6, <2>7, <2>8, <2>9
<1>6. JustifiedDeadline'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW x \in Heights,
                        HonestVotesSentBy(x, now - Delta - 1)'
                 PROVE  x <= bestJustified'[w]
        BY DEF JustifiedDeadline
    <2>1. now - Delta - 1 \in Int /\ now - Delta - 1 < now
        BY <1>0, <1>ty
    <2>2. HonestVotesSentBy(x, now - Delta - 1)
        BY <2>1, <1>u, <1>vs
    <2> QED BY <2>2, <1>u DEF JustifiedDeadline
<1>7. JustifiedTimely'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW x \in 1..bestJustified'[w], NEW t \in Int,
                        HonestVotesSentBy(x, t)'
                 PROVE  jTime'[w][x] <= t + Delta
        BY DEF JustifiedTimely
    <2>b. jTime[w][x] <= now
        BY DEF JustifiedView
    <2>0. /\ x \in Heights /\ x \in 1..bestJustified[w] /\ jTime'[w][x] = jTime[w][x]
          /\ jTime[w][x] <= now /\ jTime[w][x] \in Int /\ now \in Nat /\ Delta \in Nat
        BY <2>b, <1>ty, <1>u, ConstantFacts
    <2>1. CASE t < now
        BY <2>0, <1>vs DEF JustifiedTimely
    <2>2. CASE ~(t < now)
        BY <2>2, <2>0
    <2> QED BY <2>1, <2>2
<1>8. VoteTimes'
    BY <1>cv, <1>u DEF VoteTimes, Heights
<1>9. VoteLag'
    BY <1>jf, <1>g, <1>u, <1>cv, VoteLagStep
<1>10. Frontier'
    BY <1>u DEF Frontier
<1>11. WindowVotes'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW j \in Heights,
                        j + Omega + 1 \in Heights,
                        jTime'[w][j] >= 0, jVal'[w][j] = j, fTime'[w][j + Omega + 1] >= 0,
                        LeftTime(w, j)' >= 0
                            => Max(jTime'[w][j], fTime'[w][j + Omega + 1]) < LeftTime(w, j)'
                 PROVE  /\ voteTime'[w][j + Omega] >= 0
                        /\ voteTime'[w][j + Omega] <= Max(jTime'[w][j], fTime'[w][j + Omega + 1])
        BY DEF WindowVotes
    <2>0. LeftTime(w, j)' = LeftTime(w, j) /\ j \in Nat /\ j + Omega \in Heights
        BY <1>u, <1>0 DEF LeftTime, Heights
    <2>1. CASE fTime'[w][j + Omega + 1] = fTime[w][j + Omega + 1]
        BY <2>1, <2>0, <1>u, <1>cv, <1>ty DEF WindowVotes
    <2>2. CASE fTime'[w][j + Omega + 1] /= fTime[w][j + Omega + 1]
        <3>1. w = v /\ F0 < j + Omega + 1 /\ j + Omega + 1 <= h /\ fTime'[w][j + Omega + 1] = now
            BY <2>2, <1>ft
        <3>2. jTime[v][j] <= now /\ jTime[v][j] \in Int /\ j <= J0
            BY <3>1, <1>u, <1>ty DEF JustifiedView
        <3>3. Max(jTime'[w][j], fTime'[w][j + Omega + 1]) = now
            BY <3>1, <3>2, <1>u, <1>ty DEF Max
        <3>4. CASE j < J0
            <4>0. /\ \A y \in Heights : jTime[v][y] >= 0 <=> y <= J0
                  /\ \A y \in Heights : jTime[v][y] <= now
                BY DEF JustifiedView
            <4>1. LeftTime(v, j) = jTime[v][j + 1] /\ jTime[v][j + 1] <= now
                BY <3>4, <4>0, <1>ty DEF LeftTime
            <4>2. jTime[v][j + 1] >= 0
                BY <3>4, <4>0, <1>ty
            <4>3. now \in Int /\ LeftTime(w, j)' = jTime[v][j + 1] /\ jTime[v][j + 1] \in Int
                BY <1>ty, <4>1, <2>0, <3>1
            <4> QED BY <3>3, <4>1, <4>2, <4>3
        <3>5. CASE j = J0
            <4>1. h - J0 \in Nat /\ Omega < h - J0 /\ h - J0 <= 2 * Omega
                BY <3>1, <3>5, <1>jump, <1>jf, <1>0, <1>ty
            <4>2. Jump(h - J0) = Omega
                BY <4>1, JumpWindow
            <4>3. Round(J0, h) = j + Omega
                BY <4>2, <3>5 DEF Round
            <4> QED BY <4>3, <3>1, <3>3, <1>cv
        <3> QED BY <3>2, <3>4, <3>5 DEF Heights
    <2> QED BY <2>1, <2>2
<1>12. FaultySilent'
    BY DEF IndInv, FaultySilent, ReceiveFinalized
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv

(**************************************************************************)
(* ReceiveJustified(v, h) raises $v$'s justified view to $h$, records the *)
(* time and value for the heights in between, and casts a vote. Its       *)
(* finalized height is at most Eta above $h$ (StartGap), so if it lies    *)
(* above the window of $h$ its vote is for $h + Omega$.                   *)
(**************************************************************************)
LEMMA ReceiveJustifiedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW h \in Heights,
       ReceiveJustified(v, h)
PROVE  IndInv'
<1> USE DEF Heights
<1>i. /\ TypeOK /\ FinTimes /\ FinalizedView /\ FinalizedDeadline
      /\ JustifiedView /\ JustifiedDeadline /\ JustifiedTimely /\ VoteTimes
      /\ VoteLag /\ Frontier /\ WindowVotes /\ FaultySilent
    BY DEF IndInv
<1> USE <1>i
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat
      /\ Alpha \in Nat /\ Rho \in Nat /\ Eta \in Nat /\ Omega \in Nat /\ Omega >= 1
      /\ Gamma \in Nat /\ Omega >= Gamma /\ 2 * Omega >= Eta /\ MaxFin(Delta) \in Nat
      /\ FinPeriod * MaxFin(Delta) >= Delta /\ Eta >= Rho + MaxFin(Delta)
    BY ConstantFacts, BoundsFacts
<1>g. /\ bestJustified[v] < h
      /\ h <= bestFinalized[v]
      /\ HonestVotesSentBy(h, now - delta)
    BY ConstantFacts, SilentVotesSentBy DEF ReceiveJustified, IndInv, TypeOK
<1>u1. bestJustified' = [bestJustified EXCEPT ![v] = h]
    BY DEF ReceiveJustified
<1>u2. castVote(v, h, bestFinalized[v], {r \in activeRounds[v] : r > h})
    BY DEF ReceiveJustified
<1>u3. jTime' = [jTime EXCEPT ![v] =
                   [x \in Heights |-> IF bestJustified[v] < x /\ x <= h
                                      THEN now
                                      ELSE jTime[v][x]]]
    BY DEF ReceiveJustified
<1>u4. jVal' = [jVal EXCEPT ![v] =
                  [x \in Heights |-> IF bestJustified[v] < x /\ x <= h
                                     THEN h
                                     ELSE jVal[v][x]]]
    BY DEF ReceiveJustified
<1>u. /\ now' = now /\ fin' = fin /\ finTime' = finTime
      /\ bestFinalized' = bestFinalized /\ fTime' = fTime /\ fVoteTime' = fVoteTime
    BY DEF ReceiveJustified
<1>ty. /\ now \in Nat /\ fin \in Nat /\ h \in Nat
       /\ \A y \in Heights : finTime[y] \in Nat
       /\ \A u \in HonestValidators :
              bestFinalized[u] \in Nat /\ bestJustified[u] \in Nat /\ activeRounds[u] \subseteq Heights
       /\ \A u \in HonestValidators, y \in Heights :
              /\ voteTime[u][y] \in Int /\ fTime[u][y] \in Int
              /\ jTime[u][y] \in Int /\ jVal[u][y] \in Nat
    BY TypeFacts
<1>fty. /\ now \in Nat /\ fin \in Nat /\ finTime \in [Heights -> Nat]
       /\ bestFinalized \in [HonestValidators -> Heights]
       /\ bestJustified \in [HonestValidators -> Heights]
       /\ activeRounds \in [HonestValidators -> SUBSET Heights]
       /\ voteTime \in [HonestValidators -> [Heights -> Int]]
       /\ fTime \in [HonestValidators -> [Heights -> Int]]
       /\ jTime \in [HonestValidators -> [Heights -> Int]]
       /\ jVal \in [HonestValidators -> [Heights -> Heights]]
       /\ h \in Nat
    BY DEF TypeOK
<1> DEFINE F0 == bestFinalized[v]
           J0 == bestJustified[v]
<1>jf. J0 < h /\ h <= F0 /\ F0 <= fin /\ J0 \in Nat /\ F0 \in Nat /\ F0 >= 1
    <2>1. F0 <= fin
        BY DEF FinalizedView
    <2>2. J0 \in Nat /\ F0 \in Nat
        BY <1>ty
    <2> QED BY <1>g, <2>1, <2>2
<1>cv. /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ activeRounds' \in [HonestValidators -> SUBSET Heights]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ /\ u = v /\ h < F0 /\ x = Round(h, F0)
                 /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ h < F0 => Round(h, F0) \in Heights
       /\ h < F0 => voteTime'[v][Round(h, F0)] >= 0 /\ voteTime'[v][Round(h, F0)] <= now
       /\ \A u \in HonestValidators \ {v} : activeRounds'[u] = activeRounds[u]
       /\ activeRounds'[v] = IF h < F0
                             THEN {r \in activeRounds[v] : r > h} \cup {Round(h, F0)}
                             ELSE {r \in activeRounds[v] : r > h}
    <2>1. F0 \in Heights /\ h \in Heights /\ {r \in activeRounds[v] : r > h} \in SUBSET Heights
        BY <1>ty, <1>jf
    <2> QED BY <2>1, <1>u2, CastVoteFacts
<1>vt. \A u \in HonestValidators, y \in Heights : voteTime[u][y] \in Int /\ voteTime'[u][y] \in Int
    BY <1>ty, <1>cv
<1>keep. \A u \in HonestValidators, y \in Heights :
            voteTime[u][y] >= 0 => voteTime'[u][y] = voteTime[u][y]
    BY <1>cv, <1>vt
<1>vs. \A x \in Heights, t \in Int :
          /\ HonestVotesSentBy(x, t) => HonestVotesSentBy(x, t)'
          /\ t < now /\ HonestVotesSentBy(x, t)' => HonestVotesSentBy(x, t)
    BY <1>cv, <1>ty, VotesSentByStep
<1>jt. /\ \A x \in Heights : jTime'[v][x] = IF J0 < x /\ x <= h THEN now ELSE jTime[v][x]
       /\ \A x \in Heights : jVal'[v][x] = IF J0 < x /\ x <= h THEN h ELSE jVal[v][x]
       /\ \A w \in HonestValidators \ {v} : jTime'[w] = jTime[w] /\ jVal'[w] = jVal[w]
    <2>1. jTime \in [HonestValidators -> [Heights -> Int]] /\ jVal \in [HonestValidators -> [Heights -> Heights]]
        BY <1>fty
    <2>2. /\ \A x \in Heights : jTime'[v][x] = IF J0 < x /\ x <= h THEN now ELSE jTime[v][x]
          /\ \A w \in HonestValidators \ {v} : jTime'[w] = jTime[w]
        BY <1>u3, <2>1
    <2>3. /\ \A x \in Heights : jVal'[v][x] = IF J0 < x /\ x <= h THEN h ELSE jVal[v][x]
          /\ \A w \in HonestValidators \ {v} : jVal'[w] = jVal[w]
        BY <1>u4, <2>1
    <2> QED BY <2>2, <2>3
<1>jty. jTime' \in [HonestValidators -> [Heights -> Int]] /\ jVal' \in [HonestValidators -> [Heights -> Heights]]
    <2>1. jTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
        BY <1>fty
    <2>2. jTime' \in [HonestValidators -> [Heights -> Int]]
        BY <1>u3, <2>1
    <2>3. jVal \in [HonestValidators -> [Heights -> Heights]]
        BY <1>fty
    <2>4. jVal' \in [HonestValidators -> [Heights -> Heights]]
        BY <1>u4, <2>3
    <2> QED BY <2>2, <2>4
<1>bj. /\ bestJustified'[v] = h
       /\ \A w \in HonestValidators \ {v} : bestJustified'[w] = bestJustified[w]
       /\ \A w \in HonestValidators : bestJustified[w] <= bestJustified'[w]
       /\ bestJustified' \in [HonestValidators -> Nat]
    <2>1. bestJustified'[v] = h
        BY <1>u1, <1>fty
    <2>2. \A w \in HonestValidators \ {v} : bestJustified'[w] = bestJustified[w]
        BY <1>u1, <1>fty
    <2>3. bestJustified' \in [HonestValidators -> Nat]
        BY <1>u1, <1>fty
    <2>4. \A w \in HonestValidators : bestJustified[w] <= bestJustified'[w]
        BY <2>1, <2>2, <1>g, <1>ty
    <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>sg. F0 - h <= 2 * Omega
    BY <1>g, <1>0, <1>ty, StartGap
<1>1. TypeOK'
    BY <1>u, <1>cv, <1>jty, <1>bj DEF TypeOK
<1>2. FinTimes'
    BY <1>u DEF FinTimes
<1>3. FinalizedView'
    BY <1>u DEF FinalizedView
<1>4. FinalizedDeadline'
    BY <1>u DEF FinalizedDeadline
<1>5. JustifiedView'
    <2> SUFFICES ASSUME NEW w \in HonestValidators
                 PROVE  /\ bestJustified'[w] <= bestFinalized'[w]
                        /\ jTime'[w][0] = 0
                        /\ jVal'[w][0] = 0
                        /\ jVal'[w][bestJustified'[w]] = bestJustified'[w]
                        /\ \A x \in Heights : jTime'[w][x] >= 0 <=> x <= bestJustified'[w]
                        /\ \A x \in Heights : jTime'[w][x] <= now'
                        /\ \A x \in 1..bestJustified'[w] :
                               /\ x <= jVal'[w][x]
                               /\ HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
        BY DEF JustifiedView
    <2>0. /\ jTime[w][0] = 0 /\ jVal[w][0] = 0
          /\ jVal[w][bestJustified[w]] = bestJustified[w]
          /\ \A x \in Heights : jTime[w][x] >= 0 <=> x <= bestJustified[w]
          /\ \A x \in Heights : jTime[w][x] <= now
          /\ \A x \in 1..bestJustified[w] : x <= jVal[w][x]
          /\ \A x \in 1..bestJustified[w] : HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)
          /\ bestJustified[w] <= bestFinalized[w]
          /\ bestJustified[w] \in Nat /\ bestFinalized[w] \in Nat
        BY <1>ty DEF JustifiedView
    <2>a. ASSUME NEW y \in Heights, NEW t \in Int, HonestVotesSentBy(y, t)
          PROVE  QuorumVoted(voteTime', y, t)
        <3>1. QuorumVoted(voteTime, y, t)
            BY <2>a DEF HonestVotesSentBy, HonestVotersBy, QuorumVoted
        <3>2. \A u \in HonestValidators : 0 <= voteTime[u][y] /\ voteTime[u][y] <= t => voteTime'[u][y] = voteTime[u][y]
            BY <1>keep
        <3> QED BY <3>1, <3>2, QuorumVotedKeep
    <2>b. ASSUME NEW x \in 1..bestJustified[w], jVal'[w][x] = jVal[w][x], jTime'[w][x] = jTime[w][x]
          PROVE  HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
        <3>1. x \in Heights
            BY <2>0
        <3>2. jVal[w][x] \in Heights /\ jTime[w][x] - delta \in Int
            BY <3>1, <1>ty, <1>0
        <3>3. QuorumVoted(voteTime', jVal[w][x], jTime[w][x] - delta)
            BY <3>2, <2>0, <2>a
        <3> QED BY <2>b, <3>3 DEF HonestVotesSentBy, HonestVotersBy, QuorumVoted
    <2>1. CASE w /= v
        <3>1. /\ bestJustified'[w] = bestJustified[w] /\ jTime'[w] = jTime[w] /\ jVal'[w] = jVal[w]
              /\ now' = now /\ bestFinalized'[w] = bestFinalized[w]
            BY <2>1, <1>bj, <1>jt, <1>u
        <3>2. \A x \in 1..bestJustified[w] : HonestVotesSentBy(jVal[w][x], jTime[w][x] - delta)'
            BY <3>1, <2>b
        <3> QED BY <2>0, <3>1, <3>2
    <2>2. CASE w = v
        <3>1. bestJustified'[v] = h /\ now' = now /\ bestFinalized'[v] = F0
            BY <1>bj, <1>u
        <3>2. jTime'[v][0] = 0 /\ jVal'[v][0] = 0 /\ jVal'[v][h] = h
            BY <1>jt, <2>0, <2>2, <1>jf
        <3>3. \A x \in Heights : jTime'[v][x] >= 0 <=> x <= h
            BY <1>jt, <2>0, <2>2, <1>jf
        <3>4. \A x \in Heights : jTime'[v][x] <= now
            <4>1. now \in Nat
                BY <1>ty
            <4> QED BY <4>1, <1>jt, <2>0, <2>2
        <3>5. \A x \in 1..h : x <= jVal'[v][x]
            <4> SUFFICES ASSUME NEW x \in 1..h
                         PROVE  x <= jVal'[v][x]
                OBVIOUS
            <4>1. x \in Heights /\ x >= 1
                OBVIOUS
            <4>2. CASE x <= J0
                <5>1. x \in 1..J0 /\ jVal'[v][x] = jVal[v][x]
                    BY <4>1, <4>2, <1>jt, <1>jf
                <5> QED BY <5>1, <2>0, <2>2
            <4>3. CASE J0 < x
                BY <4>1, <4>3, <1>jt
            <4> QED BY <4>1, <4>2, <4>3, <1>jf
        <3>6. \A x \in 1..h : HonestVotesSentBy(jVal[v][x], jTime[v][x] - delta)'
            <4> SUFFICES ASSUME NEW x \in 1..h
                         PROVE  HonestVotesSentBy(jVal[v][x], jTime[v][x] - delta)'
                OBVIOUS
            <4>1. CASE x <= J0
                <5>0. x \in Heights /\ x >= 1 /\ ~(J0 < x /\ x <= h)
                    BY <4>1, <1>jf
                <5>1. jVal'[v][x] = jVal[v][x] /\ jTime'[v][x] = jTime[v][x]
                    BY <5>0, <1>jt
                <5> QED BY <2>2, <4>1, <5>0, <5>1, <2>b
            <4>2. CASE J0 < x
                <5>1. jVal'[v][x] = h /\ jTime'[v][x] = now
                    BY <4>2, <1>jt
                <5>2. QuorumVoted(voteTime', h, now - delta)
                    BY <1>g, <2>a, <1>ty, <1>0
                <5> QED BY <5>1, <5>2 DEF HonestVotesSentBy, HonestVotersBy, QuorumVoted
            <4> QED BY <4>1, <4>2, <1>jf
        <3> QED BY <2>2, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <1>jf
    <2> QED BY <2>1, <2>2
<1>6. JustifiedDeadline'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW x \in Heights,
                        HonestVotesSentBy(x, now - Delta - 1)'
                 PROVE  x <= bestJustified'[w]
        BY DEF JustifiedDeadline
    <2>1. now - Delta - 1 \in Int /\ now - Delta - 1 < now
        BY <1>0, <1>ty
    <2>2. HonestVotesSentBy(x, now - Delta - 1)
        BY <2>1, <1>u, <1>vs
    <2>3. x <= bestJustified[w] /\ bestJustified[w] \in Nat /\ x \in Nat
        BY <2>2, <1>ty DEF JustifiedDeadline
    <2> QED BY <2>3, <1>bj
<1>7. JustifiedTimely'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW x \in 1..bestJustified'[w], NEW t \in Int,
                        HonestVotesSentBy(x, t)'
                 PROVE  jTime'[w][x] <= t + Delta
        BY DEF JustifiedTimely
    <2>0. x \in Heights /\ x >= 1 /\ now \in Nat /\ Delta \in Nat
        BY <1>ty, <1>0
    <2>j. jTime'[w][x] <= now /\ jTime'[w][x] \in Int
        <3>1. \A y \in Heights : jTime[w][y] <= now
            BY DEF JustifiedView
        <3>2. jTime'[w][x] = jTime[w][x] \/ jTime'[w][x] = now
            BY <2>0, <1>jt
        <3>3. jTime[w][x] \in Int
            BY <2>0, <1>ty
        <3> QED BY <3>1, <3>2, <3>3, <2>0
    <2>1. CASE ~(t < now)
        BY <2>1, <2>j, <2>0
    <2>2. CASE t < now
        <3>1. HonestVotesSentBy(x, t)
            BY <2>2, <2>0, <1>vs
        <3>b. bestJustified[w] \in Nat
            BY <1>ty
        <3>2. CASE x <= bestJustified[w]
            <4>1. x \in 1..bestJustified[w] /\ jTime'[w][x] = jTime[w][x]
                <5>1. x \in 1..bestJustified[w]
                    BY <3>2, <3>b, <2>0
                <5>2. CASE w = v
                    BY <5>1, <5>2, <3>b, <2>0, <1>jt
                <5>3. CASE w /= v
                    BY <5>1, <5>3, <1>jt
                <5> QED BY <5>1, <5>2, <5>3
            <4> QED BY <4>1, <3>1 DEF JustifiedTimely
        <3>3. CASE ~(x <= bestJustified[w])
            <4>1. w = v /\ J0 < x /\ x <= h /\ jTime'[w][x] = now
                <5>1. w = v
                    BY <3>3, <3>b, <2>0, <1>bj
                <5>2. J0 < x /\ x <= h
                    BY <5>1, <3>3, <2>0, <1>bj, <1>jf
                <5>3. jTime'[w][x] = now
                    BY <5>1, <5>2, <2>0, <1>jt
                <5> QED BY <5>1, <5>2, <5>3
            <4>2. ~(t <= now - Delta - 1)
                <5> SUFFICES ASSUME t <= now - Delta - 1
                             PROVE  FALSE
                    OBVIOUS
                <5>1. HonestVotesSentBy(x, now - Delta - 1)
                    <6>1. now - Delta - 1 \in Int /\ \A u \in HonestValidators : voteTime[u][x] \in Int
                        BY <2>0, <1>vt
                    <6> QED BY <6>1, <3>1, VotesSentByMono
                <5>2. x <= J0
                    BY <5>1, <2>0 DEF JustifiedDeadline
                <5> QED BY <5>2, <4>1, <1>jf
            <4> QED BY <4>1, <4>2, <2>0
        <3> QED BY <3>2, <3>3
    <2> QED BY <2>1, <2>2
<1>8. VoteTimes'
    BY <1>cv, <1>u DEF VoteTimes
<1>9. VoteLag'
    BY <1>jf, <1>u, <1>cv, VoteLagStep
<1>10. Frontier'
    BY <1>u, <1>ty, <1>bj, <1>0 DEF Frontier
<1>11. WindowVotes'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW j \in Heights,
                        j + Omega + 1 \in Heights,
                        jTime'[w][j] >= 0, jVal'[w][j] = j, fTime'[w][j + Omega + 1] >= 0,
                        LeftTime(w, j)' >= 0
                            => Max(jTime'[w][j], fTime'[w][j + Omega + 1]) < LeftTime(w, j)'
                 PROVE  /\ voteTime'[w][j + Omega] >= 0
                        /\ voteTime'[w][j + Omega] <= Max(jTime'[w][j], fTime'[w][j + Omega + 1])
        BY DEF WindowVotes
    <2>0. j \in Nat /\ j + Omega \in Heights /\ fTime'[w] = fTime[w] /\ now \in Nat
        BY <1>u, <1>0, <1>ty
    <2>old. ASSUME jTime'[w][j] = jTime[w][j], jVal'[w][j] = jVal[w][j],
                   LeftTime(w, j) >= 0 => Max(jTime[w][j], fTime[w][j + Omega + 1]) < LeftTime(w, j)
            PROVE  /\ voteTime'[w][j + Omega] >= 0
                   /\ voteTime'[w][j + Omega] <= Max(jTime'[w][j], fTime'[w][j + Omega + 1])
        BY <2>old, <2>0, <1>keep DEF WindowVotes
    <2>1. CASE w /= v
        BY <2>1, <1>jt, <1>bj, <2>0, <2>old DEF LeftTime
    <2>2. CASE w = v /\ j < J0
        <3>1. j + 1 \in Nat /\ j + 1 <= J0 /\ j + 1 <= h
            BY <2>2, <2>0, <1>jf
        <3>2. jTime'[v][j] = jTime[v][j] /\ jVal'[v][j] = jVal[v][j] /\ jTime'[v][j + 1] = jTime[v][j + 1]
            BY <3>1, <2>2, <2>0, <1>jt, <1>jf
        <3>3. LeftTime(w, j)' = LeftTime(w, j)
            BY <3>1, <3>2, <2>2, <1>bj DEF LeftTime
        <3> QED BY <3>2, <3>3, <2>2, <2>0, <2>old
    <2>3. CASE w = v /\ j = J0
        BY <2>3, <1>jt, <2>old DEF LeftTime
    <2>4. CASE w = v /\ J0 < j /\ j < h
        BY <2>4, <1>jt
    <2>5. CASE w = v /\ j = h
        <3>1. jTime'[v][j] = now
            BY <2>5, <1>jt, <1>jf
        <3>2. h + Omega + 1 <= F0 /\ fTime[v][j + Omega + 1] <= now /\ fTime[v][j + Omega + 1] \in Int
            BY <2>5, <2>0, <1>ty DEF FinalizedView
        <3>3. Max(jTime'[v][j], fTime'[v][j + Omega + 1]) = now
            BY <3>1, <3>2, <2>0, <2>5 DEF Max
        <3>4. F0 - h \in Nat /\ Omega < F0 - h /\ F0 - h <= 2 * Omega
            BY <3>2, <1>sg, <1>jf, <1>0
        <3>5. Jump(F0 - h) = Omega
            BY <3>4, JumpWindow
        <3>6. h < F0 /\ Round(h, F0) = j + Omega
            BY <3>4, <3>5, <2>5, <1>0, <1>jf DEF Round
        <3> QED BY <2>5, <3>3, <3>6, <1>cv
    <2>6. CASE w = v /\ h < j
        BY <1>5, <2>6, <1>bj DEF JustifiedView
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <1>jf
<1>12. FaultySilent'
    BY DEF IndInv, FaultySilent, ReceiveJustified
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv

(**************************************************************************)
(* The core of the lag bound. Suppose time is about to advance (the       *)
(* guards of Tick hold), $w$ has justified height $j$ whose proof was     *)
(* complete by now - 2 Delta, and $x$ becomes receivable at now + 1. If   *)
(* $x$ were more than AlphaStar + Omega above $j$, then height            *)
(* $j + Omega + 1$ was finalized by now - 2 Delta, and every honest       *)
(* validator held $j$ while its finalized height passed $j + Omega$, by   *)
(* now - Delta: no validator took or left $j$ late, since $w$ would then  *)
(* hold a higher height. By WindowVotes every honest validator voted for  *)
(* $j + Omega$ by now - Delta, so $w$ would hold $j + Omega$ already.     *)
(**************************************************************************)
LEMMA WindowJustified ==
ASSUME IndInv, Tick,
       NEW w \in HonestValidators, NEW x \in 0..fin,
       finTime[x] + delta <= now + 1,
       HonestVotesSentBy(bestJustified[w], now - 2 * Delta)
PROVE  x - bestJustified[w] <= AlphaStar + Omega
<1> USE DEF Heights
<1>g1. \A u \in HonestValidators : \A y \in 0..fin :
           finTime[y] + Delta <= now => y <= bestFinalized[u]
    BY DEF Tick
<1>g2. \A u \in HonestValidators : \A y \in Heights :
           HonestVotesSentBy(y, now - Delta) => y <= bestJustified[u]
    BY ConstantFacts, SilentVotesSentBy DEF IndInv, TypeOK, Tick
<1>i. /\ TypeOK /\ FinTimes /\ FinalizedView /\ FinalizedDeadline
      /\ JustifiedView /\ JustifiedDeadline /\ JustifiedTimely /\ VoteTimes
      /\ VoteLag /\ Frontier /\ WindowVotes /\ FaultySilent
    BY DEF IndInv
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat
      /\ Omega \in Nat /\ Omega >= 1 /\ AlphaStar \in Nat
    BY ConstantFacts, BoundsFacts
<1>0n. FinPeriod * AlphaStar >= 2 * Delta + 1 - delta
    BY BoundsFacts
<1>ty. /\ now \in Nat /\ fin \in Nat
       /\ \A y \in Heights : finTime[y] \in Nat
       /\ \A u \in HonestValidators :
              bestFinalized[u] \in Nat /\ bestJustified[u] \in Nat /\ activeRounds[u] \subseteq Heights
       /\ \A u \in HonestValidators, y \in Heights :
              /\ voteTime[u][y] \in Int /\ fTime[u][y] \in Int
              /\ jTime[u][y] \in Int /\ jVal[u][y] \in Nat
    BY <1>i, TypeFacts
<1> DEFINE j == bestJustified[w]
           R == j + Omega
<1>j. j \in Nat /\ R \in Nat /\ R + 1 \in Nat
    BY <1>ty, <1>0
<1>mono. \A y \in Heights, t1 \in Int, t2 \in Int :
            t1 <= t2 /\ HonestVotesSentBy(y, t1) => HonestVotesSentBy(y, t2)
    BY <1>ty, VotesSentByMono
<1>x. x \in Nat
    OBVIOUS
<1> SUFFICES ASSUME x - j > AlphaStar + Omega
             PROVE  FALSE
    BY <1>j, <1>0
<1>1. R + 1 + AlphaStar <= x /\ R + 1 \in 0..fin /\ R + 1 >= 1
    BY <1>ty, <1>j, <1>0, <1>x
<1>2. finTime[R + 1] <= now - 2 * Delta
    <2>1. finTime[R + 1] + FinPeriod * AlphaStar <= finTime[x]
        BY <1>i, <1>1, <1>0, SpacingAtLeast
    <2>2. finTime[R + 1] \in Nat /\ finTime[x] \in Nat
        BY <1>1, <1>ty
    <2> DEFINE pc == FinPeriod * AlphaStar
    <2>3. pc \in Int /\ pc >= 2 * Delta + 1 - delta
        BY <1>0, <1>0n
    <2> HIDE DEF pc
    <2>4. finTime[R + 1] + pc <= finTime[x]
        BY <2>1 DEF pc
    <2> QED BY <2>2, <2>3, <2>4, <1>0, <1>ty
<1>3. \A u \in HonestValidators : 0 <= voteTime[u][R] /\ voteTime[u][R] <= now - Delta
    <2> SUFFICES ASSUME NEW u \in HonestValidators
                 PROVE  0 <= voteTime[u][R] /\ voteTime[u][R] <= now - Delta
        OBVIOUS
    <2>b. /\ jTime[u][j] >= 0
          /\ jVal[u][j] = j
          /\ jTime[u][j] <= now - Delta
        <3>1. CASE j = 0
            BY <1>i, <3>1, <1>ty, <1>0, VotesSentByWitness DEF JustifiedView, VoteTimes
        <3>2. CASE j >= 1
            BY <3>2, <1>ty, <1>0, <1>i, <1>mono, <1>g2 DEF JustifiedTimely, JustifiedView
        <3> QED BY <3>1, <3>2, <1>j
    <2>c. LeftTime(u, j) >= 0 => now - Delta < LeftTime(u, j)
        <3> SUFFICES ASSUME j + 1 <= bestJustified[u], ~(now - Delta < jTime[u][j + 1])
                     PROVE  FALSE
            BY DEF LeftTime
        <3> DEFINE jj == jVal[u][j + 1]
        <3>1. j + 1 <= jj /\ HonestVotesSentBy(jj, jTime[u][j + 1] - delta) /\ jj \in Nat
            <4>1. \A y \in 1..bestJustified[u] :
                      y <= jVal[u][y] /\ HonestVotesSentBy(jVal[u][y], jTime[u][y] - delta)
                BY <1>i DEF JustifiedView
            <4> QED BY <4>1, <1>ty
        <3>2. HonestVotesSentBy(jj, now - Delta)
            <4>0. jTime[u][j + 1] \in Int /\ now \in Nat
                BY <1>ty
            <4>1. jTime[u][j + 1] - delta <= now - Delta /\ jTime[u][j + 1] - delta \in Int
                BY <4>0, <1>0
            <4> QED BY <3>1, <4>1, <1>mono, <1>0, <1>ty
        <3>3. jj <= j
            BY <3>2, <3>1, <1>g2
        <3> QED BY <3>1, <3>3, <1>j
    <2>d. fTime[u][R + 1] >= 0 /\ fTime[u][R + 1] <= now - Delta
        BY <1>1, <1>ty, <1>2, <1>0, <1>g1, <1>i, <1>j DEF FinalizedView
    <2> DEFINE mx == Max(jTime[u][j], fTime[u][R + 1])
               lt == LeftTime(u, j)
    <2>t. mx \in Int /\ lt \in Int /\ mx <= now - Delta /\ now \in Nat
        <3>1. jTime[u][j] \in Int /\ fTime[u][R + 1] \in Int /\ now \in Nat
            BY <1>ty, <1>j
        <3>2. mx \in Int /\ mx <= now - Delta
            BY <3>1, <2>b, <2>d DEF Max
        <3>3. lt \in Int
            BY <1>ty DEF LeftTime
        <3> QED BY <3>1, <3>2, <3>3
    <2> HIDE DEF mx, lt
    <2>e. voteTime[u][R] >= 0 /\ voteTime[u][R] <= mx
        BY <1>j, <2>c, <2>t, <1>0, <2>b, <2>d, <1>i DEF lt, mx, WindowVotes
    <2>f. voteTime[u][R] \in Int
        BY <1>ty, <1>j
    <2> QED BY <2>e, <2>f, <2>t, <1>0
<1>4. HonestVotesSentBy(R, now - Delta)
    BY <1>3, VotesSentByAll
<1>5. R <= j
    BY <1>4, <1>j, <1>g2
<1> QED BY <1>5, <1>0, <1>j

(**************************************************************************)
(* Tick advances time by one. The deadline conjuncts follow from its      *)
(* guards. A height that becomes receivable lies within Alpha of every    *)
(* justified height: if the justification proof of $w$'s height was       *)
(* completed after now - 2 Delta, some vote for it bounds the lag by      *)
(* VoteGap; otherwise WindowJustified bounds it.                          *)
(**************************************************************************)
LEMMA TickStep ==
ASSUME IndInv, Tick
PROVE  IndInv'
<1> USE DEF Heights
<1>i. /\ TypeOK /\ FinTimes /\ FinalizedView /\ FinalizedDeadline
      /\ JustifiedView /\ JustifiedDeadline /\ JustifiedTimely /\ VoteTimes
      /\ VoteLag /\ Frontier /\ WindowVotes /\ FaultySilent
    BY DEF IndInv
<1> USE <1>i
<1>0. /\ delta \in Nat /\ delta >= 1 /\ Delta \in Nat /\ FinPeriod \in Nat
      /\ Alpha \in Nat /\ Rho \in Nat /\ Omega \in Nat /\ AlphaStar \in Nat /\ MaxFin(2 * Delta) \in Nat
      /\ Alpha >= AlphaStar + Omega /\ Alpha >= MaxFin(2 * Delta) + Rho
    BY ConstantFacts, BoundsFacts
<1>0n. 2 * Delta <= FinPeriod * MaxFin(2 * Delta)
    BY BoundsFacts
<1>g1. \A u \in HonestValidators : \A y \in 0..fin :
           finTime[y] + Delta <= now => y <= bestFinalized[u]
    BY DEF Tick
<1>g2. \A u \in HonestValidators : \A y \in Heights :
           HonestVotesSentBy(y, now - Delta) => y <= bestJustified[u]
    BY ConstantFacts, SilentVotesSentBy DEF IndInv, TypeOK, Tick
<1>u. /\ now' = now + 1
      /\ fin' = fin /\ finTime' = finTime /\ bestFinalized' = bestFinalized
      /\ bestJustified' = bestJustified /\ activeRounds' = activeRounds
      /\ voteTime' = voteTime /\ fTime' = fTime /\ jTime' = jTime /\ jVal' = jVal /\ fVoteTime' = fVoteTime
    BY DEF Tick
<1>ty. /\ now \in Nat /\ fin \in Nat
       /\ \A y \in Heights : finTime[y] \in Nat
       /\ \A u \in HonestValidators :
              bestFinalized[u] \in Nat /\ bestJustified[u] \in Nat /\ activeRounds[u] \subseteq Heights
       /\ \A u \in HonestValidators, y \in Heights :
              /\ voteTime[u][y] \in Int /\ fTime[u][y] \in Int
              /\ jTime[u][y] \in Int /\ jVal[u][y] \in Nat
    BY TypeFacts
<1>1. TypeOK'
    BY <1>u DEF TypeOK
<1>2. FinTimes'
    BY <1>u, <1>ty DEF FinTimes
<1>3. FinalizedView'
    BY <1>u, <1>ty DEF FinalizedView
<1>4. FinalizedDeadline'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW y \in 0..fin',
                        finTime'[y] + Delta < now'
                 PROVE  y <= bestFinalized'[u]
        BY DEF FinalizedDeadline
    <2>0. y \in Nat /\ finTime[y] \in Nat /\ finTime'[y] = finTime[y] /\ now' = now + 1
        BY <1>u, <1>ty
    <2>1. finTime[y] + Delta <= now
        BY <2>0, <1>0, <1>ty
    <2> QED BY <2>1, <1>g1, <1>u
<1>5. JustifiedView'
    <2>1. \A u \in HonestValidators : \A y \in 1..bestJustified[u] :
              HonestVotesSentBy(jVal[u][y], jTime[u][y] - delta)' = HonestVotesSentBy(jVal[u][y], jTime[u][y] - delta)
        BY <1>u DEF HonestVotesSentBy, HonestVotersBy
    <2> QED BY <2>1, <1>u, <1>ty DEF JustifiedView
<1>6. JustifiedDeadline'
    BY <1>u, <1>ty, <1>0, <1>g2 DEF JustifiedDeadline, HonestVotersBy, HonestVotesSentBy
<1>7. JustifiedTimely'
    BY <1>u DEF JustifiedTimely, HonestVotesSentBy, HonestVotersBy
<1>8. VoteTimes'
    BY <1>u, <1>ty DEF VoteTimes
<1>9. VoteLag'
    BY <1>u DEF VoteLag
<1>10. Frontier'
    <2> SUFFICES ASSUME NEW w \in HonestValidators, NEW x \in 0..fin,
                        finTime[x] + delta <= now + 1
                 PROVE  x - bestJustified[w] <= Alpha
        BY <1>u DEF Frontier
    <2>0. x \in Nat /\ finTime[x] \in Nat /\ bestJustified[w] \in Nat
        BY <1>ty
    <2>1. CASE finTime[x] + delta <= now
        BY <2>1 DEF Frontier
    <2>2. CASE ~(finTime[x] + delta <= now)
        <3> DEFINE j == bestJustified[w]
        <3>a. HonestVotesSentBy(j, now)
            <4>1. CASE j = 0
                BY <4>1, VotesSentByAll DEF VoteTimes
            <4>2. CASE j >= 1
                <5>1. jVal[w][j] = j
                    BY DEF JustifiedView
                <5>2. \A y \in 1..bestJustified[w] : HonestVotesSentBy(jVal[w][y], jTime[w][y] - delta)
                    BY DEF JustifiedView
                <5>3. HonestVotesSentBy(j, jTime[w][j] - delta)
                    BY <4>2, <5>1, <5>2, <2>0
                <5>4. jTime[w][j] - delta <= now /\ jTime[w][j] - delta \in Int
                    BY <1>ty, <1>0 DEF JustifiedView
                <5> QED BY <5>3, <5>4, <1>ty, VotesSentByMono
            <4> QED BY <4>1, <4>2, <2>0
        <3>A. CASE ~HonestVotesSentBy(j, now - 2 * Delta)
            <4>1. PICK u0 \in HonestValidators :
                      0 <= voteTime[u0][j] /\ now - 2 * Delta < voteTime[u0][j] /\ voteTime[u0][j] <= now
                BY <1>ty, <1>0, <3>A, <3>a, VotesSentByLate
            <4>2. /\ voteTime[u0][j] >= 0 /\ now + 1 <= voteTime[u0][j] + 2 * Delta
                  /\ voteTime[u0][j] \in Int
                BY <4>1, <1>ty, <1>0
            <4>3. x - j <= Rho + MaxFin(2 * Delta)
                <5>1. j \in Heights /\ now + 1 \in Int /\ 2 * Delta \in Int
                    BY <1>ty, <1>0
                <5> QED BY <4>2, <5>1, <1>0, <1>0n, VoteGap
            <4> QED BY <4>3, <1>0, <2>0
        <3>B. CASE HonestVotesSentBy(j, now - 2 * Delta)
            BY <3>B, <1>0, <2>0, WindowJustified
        <3> QED BY <3>A, <3>B
    <2> QED BY <2>1, <2>2
<1>11. WindowVotes'
    BY <1>u DEF WindowVotes, LeftTime, Max
<1>12. FaultySilent'
    BY DEF IndInv, FaultySilent, Tick
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv

(**************************************************************************)
(* A step that changes no variable preserves the invariant.               *)
(**************************************************************************)
LEMMA StutterStep ==
ASSUME IndInv, UNCHANGED vars
PROVE  IndInv'
BY DEF vars, IndInv, TypeOK, FinTimes, FinalizedView, FinalizedDeadline, JustifiedView, HonestVotesSentBy, HonestVotersBy, JustifiedDeadline, JustifiedTimely, VoteTimes, VoteLag, Frontier, WindowVotes, LeftTime, Max, FaultySilent

(**************************************************************************)
(* Every step of SilentNext, and every stuttering step, preserves IndInv. *)
(**************************************************************************)
THEOREM IndInvStep == IndInv /\ [SilentNext]_vars => IndInv'
<1> SUFFICES ASSUME IndInv, [SilentNext]_vars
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
<1>5. CASE UNCHANGED vars
    BY <1>5, StutterStep
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF SilentNext, EnvNext, HonestNext

(**************************************************************************)
(* IndInv holds in every state of every behavior of SilentSpec.           *)
(**************************************************************************)
THEOREM IndInvTheorem == SilentSpec => []IndInv
<1>1. Init => IndInv
    BY InitIndInv
<1>2. IndInv /\ [SilentNext]_vars => IndInv'
    BY IndInvStep
<1> QED BY <1>1, <1>2, PTL DEF SilentSpec

(**************************************************************************)
(* The invariant bounds the lag: the finalized height of an honest        *)
(* validator was receivable, so it is at most Alpha above every justified *)
(* height (Frontier).                                                     *)
(**************************************************************************)
LEMMA LagFromInv == IndInv => LagBound(Alpha)
<1> SUFFICES ASSUME IndInv, NEW v1 \in HonestValidators, NEW v2 \in HonestValidators
             PROVE  bestFinalized[v1] - bestJustified[v2] <= Alpha
    BY DEF LagBound
<1>0. Alpha \in Nat /\ bestFinalized[v1] \in Nat /\ bestJustified[v2] \in Nat /\ bestFinalized[v1] <= fin
    <2>1. Alpha \in Nat
        BY BoundsFacts
    <2> QED BY <2>1 DEF IndInv, TypeOK, FinalizedView, Heights
<1>1. CASE bestFinalized[v1] = 0
    BY <1>0, <1>1
<1>2. CASE bestFinalized[v1] >= 1
    <2>1. finTime[bestFinalized[v1]] + delta <= now
        BY <1>2, FinalizedReceivable DEF IndInv
    <2> QED BY <1>0, <2>1 DEF IndInv, Frontier
<1> QED BY <1>0, <1>1, <1>2

(**************************************************************************)
(* The lag of the justification layer is bounded by Alpha in every state  *)
(* of every behavior.                                                     *)
(**************************************************************************)
THEOREM LagTheorem == SilentSpec => []LagBound(Alpha)
BY IndInvTheorem, LagFromInv, PTL

(**************************************************************************)
(* The invariant implies the bound on received blocks in every state.     *)
(**************************************************************************)
LEMMA ReceiveBoundFromInv == IndInv => ReceiveBound(Gamma)
BY ReceiveJump DEF ReceiveBound, IndInv

(**************************************************************************)
(* In every state of every behavior of SilentSpec, every receivable       *)
(* height lies at most Gamma above the finalized height of every honest   *)
(* validator.                                                             *)
(**************************************************************************)
THEOREM ReceiveBoundTheorem == SilentSpec => []ReceiveBound(Gamma)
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
    BY BoundsFacts DEF IndInv, TypeOK, FinalizedView, Heights
<1>1. CASE bestFinalized[v1] = 0
    BY <1>0, <1>1
<1>2. CASE bestFinalized[v1] >= 1
    <2>1. finTime[bestFinalized[v1]] + delta <= now
        BY <1>2, FinalizedReceivable DEF IndInv
    <2> QED BY <1>0, <2>1, ReceiveJump DEF IndInv
<1> QED BY <1>0, <1>1, <1>2

(**************************************************************************)
(* In every state of every behavior of SilentSpec, the finalized heights  *)
(* of two honest validators differ by at most Gamma.                      *)
(**************************************************************************)
THEOREM FinalizedSpreadTheorem == SilentSpec => []FinalizedSpread(Gamma)
BY IndInvTheorem, FinalizedSpreadFromInv, PTL

=============================================================================
