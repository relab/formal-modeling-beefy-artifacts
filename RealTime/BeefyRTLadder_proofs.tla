----------------------- MODULE BeefyRTLadder_proofs -------------------------
(**************************************************************************)
(* TLAPS proof that the lag of the justification layer has no bound in    *)
(* the real-time model with faulty votes (Spec of BeefyRT.tla), for the   *)
(* model parameters of BeefyRTLadder.tla: three honest validators, one    *)
(* faulty validator, the quorums of at least three of the four, delta =   *)
(* 1, Delta = 3, and K = 1.                                               *)
(*                                                                        *)
(* TLAPS proves that a property holds in every behavior of a              *)
(* specification, not that a behavior exists. The proof is therefore      *)
(* about the strategy LadderSpec of BeefyRTLadder.tla:                    *)
(*  - LadderRefinesSpec: every behavior of LadderSpec is a behavior of    *)
(*    Spec, since every step of the strategy is a step of Next;           *)
(*  - IndInvTheorem: IndInv is an inductive invariant of LadderSpec; it   *)
(*    describes the state after each step of the prefix and of an         *)
(*    iteration;                                                          *)
(*  - LadderEnabled: in every state that satisfies IndInv, the next step  *)
(*    of the strategy is enabled, so the strategy is never stuck;         *)
(*  - LagTheorem: the lag exceeds $a$ once $v3$ has completed more than   *)
(*    $2 a$ justification proofs after the prefix;                        *)
(*  - NoLagBound: if the strategy keeps taking steps (FairLadderSpec),    *)
(*    the lag eventually exceeds every natural number;                    *)
(*  - LadderImpliesFairness: FairLadderSpec implies Fairness, the         *)
(*    fairness condition of FairSpec: for every height $h$, every honest  *)
(*    validator eventually holds $h$ or a higher height, so that its      *)
(*    receive actions for $h$ are disabled forever, and the strategy      *)
(*    takes Tick steps forever;                                           *)
(*  - LadderRefinesFairSpec: every behavior of FairLadderSpec is a        *)
(*    behavior of FairSpec, by LadderRefinesSpec (the safety part) and    *)
(*    LadderImpliesFairness (the fairness part).                          *)
(* LagUnbounded combines the last two. That FairLadderSpec has a behavior *)
(* is not proved here; it follows from machine closure.                   *)
(*                                                                        *)
(* ParametersOK shows that the model parameters satisfy the assumptions   *)
(* of BeefyRT.tla, none of which this module uses.                        *)
(**************************************************************************)
EXTENDS BeefyRTLadder, TLAPS, NaturalsInduction, FiniteSetTheorems

(**************************************************************************)
(* The inductive invariant                                                *)
(**************************************************************************)

(**************************************************************************)
(* Honest validator $v$ has voted for height $h$.                         *)
(**************************************************************************)
Voted(v, h) == voteTime[v][h] >= 0

(**************************************************************************)
(* The gap of $v0$, its finalized minus its justified height, when it     *)
(* receives the justification of $rec$ in the current iteration.          *)
(**************************************************************************)
Gap == now - 2 - rec - (IF sec THEN 1 ELSE 0)

(**************************************************************************)
(* The types of the variables that the invariant mentions.                *)
(**************************************************************************)
LTypes ==
    /\ now \in Nat
    /\ fin \in Nat
    /\ finTime \in [Heights -> Nat]
    /\ bestFinalized \in [HonestValidators -> Nat]
    /\ bestJustified \in [HonestValidators -> Nat]
    /\ voteTime \in [HonestValidators -> [Heights -> Int]]
    /\ fVoteTime \in [FaultyValidators -> [Heights -> Int]]
    /\ pc \in {"pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"}
    /\ pre \in 0..33
    /\ sec \in BOOLEAN
    /\ rec \in Nat
    /\ win \in Nat
    /\ hold \in BOOLEAN
    /\ hs \in Nat
    /\ iter \in Nat

(**************************************************************************)
(* The parts of a state of the prefix: the clock and the finalized        *)
(* heights; the finalized and justified heights of $v0$, $v2$, and $v1$;  *)
(* and the times of the votes of $v0$, of $v2$, of $v1$, and of $v3$,     *)
(* where $-1$ stands for a vote that is not cast.                         *)
(**************************************************************************)
PClock(t, f) ==
    /\ now = t
    /\ fin = f
    /\ \A h \in 0..fin : finTime[h] = h

PViews(a0, a1, a2, b0, b1, b2) ==
    /\ bestFinalized[v0] = a0
    /\ bestFinalized[v1] = a1
    /\ bestFinalized[v2] = a2
    /\ bestJustified[v0] = b0
    /\ bestJustified[v1] = b1
    /\ bestJustified[v2] = b2

PVotes0(t1, t2, t3, t4) ==
    /\ voteTime[v0][0] = 0
    /\ voteTime[v0][1] = t1
    /\ voteTime[v0][2] = t2
    /\ voteTime[v0][3] = t3
    /\ voteTime[v0][4] = t4
    /\ \A h \in Heights : h > 4 => voteTime[v0][h] = -1

PVotes2(t2, t4) ==
    /\ voteTime[v2][0] = 0
    /\ voteTime[v2][1] = -1
    /\ voteTime[v2][2] = t2
    /\ voteTime[v2][3] = -1
    /\ voteTime[v2][4] = t4
    /\ \A h \in Heights : h > 4 => voteTime[v2][h] = -1

PVotes1(t1, t2, t3, t5) ==
    /\ voteTime[v1][0] = 0
    /\ voteTime[v1][1] = t1
    /\ voteTime[v1][2] = t2
    /\ voteTime[v1][3] = t3
    /\ voteTime[v1][4] = -1
    /\ voteTime[v1][5] = t5
    /\ \A h \in Heights : h > 5 => voteTime[v1][h] = -1

PFaulty(t1, t3) ==
    /\ fVoteTime[v3][0] = 0
    /\ fVoteTime[v3][1] = t1
    /\ fVoteTime[v3][2] = -1
    /\ fVoteTime[v3][3] = t3
    /\ \A h \in Heights : h > 3 => fVoteTime[v3][h] = -1

(**************************************************************************)
(* The state after the first $k$ steps of the prefix, part by part: each  *)
(* line gives the steps after which a part has the given values.          *)
(**************************************************************************)
PrefixState(k) ==
    /\ k \in 0..0 => PClock(0, 0)
    /\ k \in 1..1 => PClock(1, 0)
    /\ k \in 2..2 => PClock(1, 1)
    /\ k \in 3..3 => PClock(2, 1)
    /\ k \in 4..4 => PClock(2, 2)
    /\ k \in 5..5 => PClock(3, 2)
    /\ k \in 6..6 => PClock(3, 3)
    /\ k \in 7..12 => PClock(4, 3)
    /\ k \in 13..13 => PClock(4, 4)
    /\ k \in 14..18 => PClock(5, 4)
    /\ k \in 19..19 => PClock(5, 5)
    /\ k \in 20..25 => PClock(6, 5)
    /\ k \in 26..26 => PClock(6, 6)
    /\ k \in 27..31 => PClock(7, 6)
    /\ k \in 32..32 => PClock(7, 7)
    /\ k \in 33..33 => PClock(8, 7)
    /\ k \in 0..7 => PViews(0, 0, 0, 0, 0, 0)
    /\ k \in 8..8 => PViews(2, 0, 0, 0, 0, 0)
    /\ k \in 9..9 => PViews(3, 0, 0, 0, 0, 0)
    /\ k \in 10..10 => PViews(3, 0, 3, 0, 0, 0)
    /\ k \in 11..14 => PViews(3, 2, 3, 0, 0, 0)
    /\ k \in 15..15 => PViews(3, 4, 3, 0, 0, 0)
    /\ k \in 16..16 => PViews(3, 4, 3, 0, 1, 0)
    /\ k \in 17..17 => PViews(3, 4, 3, 1, 1, 0)
    /\ k \in 18..20 => PViews(4, 4, 3, 1, 1, 0)
    /\ k \in 21..21 => PViews(4, 4, 5, 1, 1, 0)
    /\ k \in 22..22 => PViews(4, 4, 5, 1, 1, 2)
    /\ k \in 23..23 => PViews(4, 4, 5, 2, 1, 2)
    /\ k \in 24..24 => PViews(5, 4, 5, 2, 1, 2)
    /\ k \in 25..27 => PViews(5, 5, 5, 2, 1, 2)
    /\ k \in 28..28 => PViews(5, 5, 6, 2, 1, 2)
    /\ k \in 29..29 => PViews(5, 6, 6, 2, 1, 2)
    /\ k \in 30..33 => PViews(6, 6, 6, 2, 1, 2)
    /\ k \in 0..7 => PVotes0(-1, -1, -1, -1)
    /\ k \in 8..8 => PVotes0(4, -1, -1, -1)
    /\ k \in 9..17 => PVotes0(4, 4, -1, -1)
    /\ k \in 18..23 => PVotes0(4, 4, 5, -1)
    /\ k \in 24..33 => PVotes0(4, 4, 5, 6)
    /\ k \in 0..9 => PVotes2(-1, -1)
    /\ k \in 10..20 => PVotes2(4, -1)
    /\ k \in 21..33 => PVotes2(4, 6)
    /\ k \in 0..10 => PVotes1(-1, -1, -1, -1)
    /\ k \in 11..14 => PVotes1(4, -1, -1, -1)
    /\ k \in 15..15 => PVotes1(4, 5, -1, -1)
    /\ k \in 16..28 => PVotes1(4, 5, 5, -1)
    /\ k \in 29..33 => PVotes1(4, 5, 5, 7)
    /\ k \in 0..11 => PFaulty(-1, -1)
    /\ k \in 12..30 => PFaulty(4, -1)
    /\ k \in 31..33 => PFaulty(4, 7)

(**************************************************************************)
(* During the prefix, the variables of the strategy keep their initial    *)
(* values.                                                                *)
(**************************************************************************)
PrefixInv ==
    /\ pre \in 0..32
    /\ PrefixState(pre)
    /\ sec = FALSE
    /\ rec = 3
    /\ win = 2
    /\ hold = FALSE
    /\ hs = 0
    /\ iter = 0

(**************************************************************************)
(* Where the strategy is: the justification of $rec$ is handed out in the *)
(* first time unit, the faulty validator votes in the last one, and only  *)
(* an iteration of two time units has a second one.                       *)
(**************************************************************************)
Control ==
    /\ pc \in {"rjd", "rj0"} => ~sec
    /\ pc = "fv" => Last
    /\ sec => Two
    /\ rec >= 3

(**************************************************************************)
(* $win$ is a power of two. Until the gap of $v0$ passes $2 win$, it lies *)
(* in the window of $win$ when $v0$ receives a justification; after, it   *)
(* is $2 win$ then, for at most $win - 1$ heights above $hs$.             *)
(**************************************************************************)
Mode ==
    /\ win >= 2
    /\ NextPowerOfTwo[win] = win
    /\ ~hold => win < Gap /\ Gap <= 2 * win - 1
    /\ hold => Gap = 2 * win /\ 1 <= rec - hs /\ rec - hs <= win - 1

(**************************************************************************)
(* Height $h$ is finalized at time $h$, up to the current time once the   *)
(* strategy has finalized the height of this time unit.                   *)
(**************************************************************************)
Finality ==
    /\ fin = IF pc = "tick" THEN now ELSE now - 1
    /\ \A h \in 0..fin : finTime[h] = h

(**************************************************************************)
(* Each honest validator has received the height finalized one time unit  *)
(* ago once it has taken its receive step of this time unit, and the      *)
(* height before it until then.                                           *)
(**************************************************************************)
FinalizedViews ==
    /\ bestFinalized[v2] = IF pc \in {"rjd", "rj0", "rf2"} THEN now - 2 ELSE now - 1
    /\ bestFinalized[v1] = IF pc \in {"rjd", "rj0", "rf2", "rf1"} THEN now - 2 ELSE now - 1
    /\ bestFinalized[v0] = IF pc \in {"rjd", "rj0", "rf2", "rf1", "rf0"} THEN now - 2 ELSE now - 1

(**************************************************************************)
(* $v0$ holds $rec$ once it has received its justification, and $rec - 1$ *)
(* until then; the validator of the parity of $rec$ holds $rec$ once it   *)
(* has received its justification, and $rec - 2$ until then; the other    *)
(* one holds $rec - 1$.                                                   *)
(**************************************************************************)
JustifiedViews ==
    /\ bestJustified[v0] = IF pc \in {"rjd", "rj0"} THEN rec - 1 ELSE rec
    /\ bestJustified[Dec(rec)] = IF pc = "rjd" THEN rec - 2 ELSE rec
    /\ bestJustified[Oth(rec)] = rec - 1

(**************************************************************************)
(* The faulty validator voted for $rec$ when the previous iteration       *)
(* ended, one time unit before the current one started. It has voted for  *)
(* $rec + 1$ only if this iteration has taken that step, in this time     *)
(* unit, and for no height above.                                         *)
(**************************************************************************)
FaultyVotes ==
    /\ fVoteTime[v3][rec] = now - 1 - (IF sec THEN 1 ELSE 0)
    /\ pc \in {"fin", "tick"} /\ Last => fVoteTime[v3][rec + 1] = now
    /\ ~(pc \in {"fin", "tick"} /\ Last) => fVoteTime[v3][rec + 1] < 0
    /\ \A h \in Heights : h > rec + 1 => fVoteTime[v3][h] < 0

(**************************************************************************)
(* No vote is cast in the future, and when the justification of $rec$ is  *)
(* handed out, $v0$ and the validator of its parity voted for $rec$       *)
(* before the current time.                                               *)
(**************************************************************************)
VoteTimes ==
    /\ \A v \in HonestValidators : \A h \in Heights : voteTime[v][h] <= now
    /\ pc \in {"rjd", "rj0"} => voteTime[v0][rec] <= now - 1 /\ voteTime[Dec(rec)][rec] <= now - 1

(**************************************************************************)
(* From height 3 on, $v2$ has voted for no odd and $v1$ for no even       *)
(* height, so no height has the votes of all three honest validators.     *)
(**************************************************************************)
Parity == \A h \in Heights : h >= 3 => ~Voted(Oth(h), h)

(**************************************************************************)
(* From height 3 on, every height that $v0$ has voted for also has the    *)
(* vote of the validator of its parity.                                   *)
(**************************************************************************)
Paired == \A h \in Heights : h >= 3 /\ Voted(v0, h) => Voted(Dec(h), h)

(**************************************************************************)
(* The gap of every honest validator is at least 3, and it has voted in   *)
(* the round its round selection selects.                                 *)
(**************************************************************************)
Current ==
    \A v \in HonestValidators :
        /\ bestFinalized[v] - bestJustified[v] >= 3
        /\ Voted(v, Round(bestJustified[v], bestFinalized[v]))

(**************************************************************************)
(* $v0$ has voted for the $win$ heights above the one it holds.           *)
(**************************************************************************)
Low == \A h \in Heights : bestJustified[v0] < h /\ h <= bestJustified[v0] + win => Voted(v0, h)

(**************************************************************************)
(* Once its gap has passed $2 win$, $v0$ has also voted in round $j + 2   *)
(* win$ from every height $j$ from $hs$ up to the one below the height it *)
(* holds.                                                                 *)
(**************************************************************************)
High ==
    hold => \A h \in Heights :
                hs + 2 * win <= h /\ h <= bestJustified[v0] - 1 + 2 * win => Voted(v0, h)

(**************************************************************************)
(* The number of iterations is at most twice the gap.                     *)
(**************************************************************************)
Count ==
    /\ ~hold => iter <= Gap + win
    /\ hold => iter <= 3 * win + (rec - hs) - 1

LoopInv ==
    /\ Control
    /\ Mode
    /\ Finality
    /\ FinalizedViews
    /\ JustifiedViews
    /\ FaultyVotes
    /\ VoteTimes
    /\ Parity
    /\ Paired
    /\ Current
    /\ Low
    /\ High
    /\ Count

IndInv ==
    /\ LTypes
    /\ pc = "pre" => PrefixInv
    /\ pc /= "pre" => LoopInv

(**************************************************************************)
(* Arithmetic                                                             *)
(**************************************************************************)

(**************************************************************************)
(* The model parameters of the strategy satisfy the assumptions of        *)
(* BeefyRT.tla: this proof uses none of them.                             *)
(**************************************************************************)
THEOREM ParametersOK ==
    /\ HonestValidators /= {}
    /\ IsFiniteSet(HonestValidators)
    /\ delta \in Nat \ {0}
    /\ Delta \in Nat
    /\ delta <= Delta
    /\ K \in Nat \ {0}
    /\ HonestValidators \cap FaultyValidators = {}
    /\ \A Q \in Quorums : Q \subseteq Validators
    /\ \A Q1, Q2 \in Quorums : \E v \in HonestValidators : v \in (Q1 \cap Q2)
    /\ \A Q \in Quorums : \A S \in SUBSET Validators : Q \subseteq S => S \in Quorums
    /\ HonestValidators \in Quorums
<1>p. /\ v0 /= v2 /\ v0 /= v1 /\ v2 /= v1 /\ v3 /= v0 /\ v3 /= v2 /\ v3 /= v1
      /\ HonestValidators = {v0, v1, v2} /\ FaultyValidators = {v3}
      /\ Quorums = {{v0, v1, v2}, {v0, v1, v3}, {v0, v2, v3}, {v1, v2, v3}, {v0, v1, v2, v3}}
      /\ delta = 1 /\ Delta = 3 /\ K = 1
    BY LadderParameters
<1>1. HonestValidators /= {} /\ delta \in Nat \ {0} /\ Delta \in Nat /\ delta <= Delta /\ K \in Nat \ {0}
    BY <1>p
<1>2. IsFiniteSet(HonestValidators)
    BY <1>p, FS_EmptySet, FS_AddElement
<1>3. HonestValidators \cap FaultyValidators = {}
    BY <1>p
<1>4. Validators = {v0, v1, v2, v3}
    BY <1>p DEF Validators
<1>5. \A Q \in Quorums : Q \subseteq Validators
    BY <1>p, <1>4
<1>6. \A Q1, Q2 \in Quorums : \E v \in HonestValidators : v \in (Q1 \cap Q2)
    BY <1>p
<1>7. \A Q \in Quorums : \A S \in SUBSET Validators : Q \subseteq S => S \in Quorums
    <2> SUFFICES ASSUME NEW Q \in Quorums, NEW S \in SUBSET Validators, Q \subseteq S
                 PROVE  S \in Quorums
        OBVIOUS
    <2>1. S \subseteq {v0, v1, v2, v3}
        BY <1>4
    <2> QED BY <1>p, <2>1
<1>8. HonestValidators \in Quorums
    BY <1>p, <1>4
<1> QED BY <1>1, <1>2, <1>3, <1>5, <1>6, <1>7, <1>8

(**************************************************************************)
(* The parameters, in the form the proofs use them.                       *)
(**************************************************************************)
LEMMA ParameterFacts ==
    /\ v0 /= v2 /\ v0 /= v1 /\ v2 /= v1
    /\ v3 /= v0 /\ v3 /= v2 /\ v3 /= v1
    /\ HonestValidators = {v0, v1, v2}
    /\ FaultyValidators = {v3}
    /\ Quorums = {{v0, v1, v2}, {v0, v1, v3}, {v0, v2, v3}, {v1, v2, v3}, {v0, v1, v2, v3}}
    /\ delta = 1
    /\ Delta = 3
    /\ FinPeriod = 1
BY LadderParameters DEF FinPeriod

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
(* NextPowerOfTwo returns a positive natural number.                      *)
(**************************************************************************)
LEMMA NextPowerOfTwoBounds ==
\A x \in Nat : NextPowerOfTwo[x] \in Nat /\ NextPowerOfTwo[x] >= 1
<1> DEFINE P(n) == NextPowerOfTwo[n] \in Nat /\ NextPowerOfTwo[n] >= 1
<1>1. ASSUME NEW n \in Nat, \A m \in 0 .. (n - 1) : P(m)
      PROVE  P(n)
    BY <1>1, NextPowerOfTwoDef
<1>2. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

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
(* Twice a power of two is a power of two.                                *)
(**************************************************************************)
LEMMA NextPowerOfTwoDouble ==
ASSUME NEW w \in Nat, w >= 1, NextPowerOfTwo[w] = w
PROVE  NextPowerOfTwo[2 * w] = 2 * w
<1>1. 2 * w \in Nat /\ ~(2 * w <= 1) /\ (2 * w + 1) \div 2 = w
    OBVIOUS
<1>2. NextPowerOfTwo[2 * w] = 2 * NextPowerOfTwo[(2 * w + 1) \div 2]
    BY <1>1, NextPowerOfTwoDef
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* The jump for a positive gap is a positive natural number.              *)
(**************************************************************************)
LEMMA JumpType ==
ASSUME NEW g \in Nat
PROVE  Jump(g) \in Nat /\ Jump(g) >= 1
BY NextPowerOfTwoBounds DEF Jump

(**************************************************************************)
(* If $w$ is a power of two, the jump for every gap in the window         *)
(* $(w, 2 w]$ is $w$.                                                     *)
(**************************************************************************)
LEMMA JumpWindow ==
ASSUME NEW w \in Nat, w >= 1, NextPowerOfTwo[w] = w, NEW g \in Nat, w < g, g <= 2 * w
PROVE  Jump(g) = w
<1> DEFINE m == (g + 1) \div 2
<1>1. m \in Nat /\ w < 2 * m /\ m <= w
    OBVIOUS
<1> QED BY <1>1, NextPowerOfTwoWindow DEF Jump

(**************************************************************************)
(* The jump for a gap of at least 3 is even.                              *)
(**************************************************************************)
LEMMA JumpEven ==
ASSUME NEW g \in Nat, g >= 3
PROVE  Jump(g) \in Nat /\ Jump(g) >= 2 /\ Jump(g) % 2 = 0
<1> DEFINE m == (g + 1) \div 2
           n == (m + 1) \div 2
<1>1. m \in Nat /\ ~(m <= 1) /\ n \in Nat
    OBVIOUS
<1>2. NextPowerOfTwo[m] = 2 * NextPowerOfTwo[n]
    BY <1>1, NextPowerOfTwoDef
<1>3. NextPowerOfTwo[n] \in Nat /\ NextPowerOfTwo[n] >= 1
    BY <1>1, NextPowerOfTwoBounds
<1> HIDE DEF m, n
<1>4. Jump(g) = 2 * NextPowerOfTwo[n]
    BY <1>2 DEF Jump, m
<1> QED BY <1>3, <1>4

(**************************************************************************)
(* The jumps for the gaps of the prefix.                                  *)
(**************************************************************************)
LEMMA SmallJumps == Jump(1) = 1 /\ Jump(2) = 1 /\ Jump(3) = 2 /\ Jump(4) = 2 /\ Jump(5) = 4
<1>1. NextPowerOfTwo[1] = 1
    BY NextPowerOfTwoDef
<1>2. NextPowerOfTwo[2] = 2
    BY <1>1, NextPowerOfTwoDef
<1>3. NextPowerOfTwo[3] = 4
    BY <1>2, NextPowerOfTwoDef
<1> QED BY <1>1, <1>2, <1>3 DEF Jump

(**************************************************************************)
(* The validators that take the even and the odd justified heights.       *)
(**************************************************************************)
LEMMA DecFacts ==
ASSUME NEW h \in Nat
PROVE  /\ Dec(h) \in {v1, v2} /\ Oth(h) \in {v1, v2}
       /\ Dec(h) \in HonestValidators /\ Oth(h) \in HonestValidators
       /\ Dec(h) /= Oth(h) /\ Dec(h) /= v0 /\ Oth(h) /= v0
       /\ Dec(h + 1) = Oth(h) /\ Oth(h + 1) = Dec(h)
       /\ \A e \in Nat : e % 2 = 0 => Dec(h + e) = Dec(h) /\ Oth(h + e) = Oth(h)
BY ParameterFacts DEF Dec, Oth

(**************************************************************************)
(* A set of validators that contains $v0$, one of $v1$ and $v2$, and $v3$ *)
(* is a quorum, and every quorum contains $v3$ or both $v1$ and $v2$.     *)
(**************************************************************************)
LEMMA QuorumOfThree ==
ASSUME NEW d \in {v1, v2}, NEW S \in SUBSET {v0, v1, v2, v3}, v0 \in S, d \in S, v3 \in S
PROVE  S \in Quorums
<1>1. CASE v2 \in S /\ v1 \in S
    <2>1. S = {v0, v1, v2, v3}
        BY <1>1
    <2> QED BY <2>1, ParameterFacts
<1>2. CASE v2 \in S /\ v1 \notin S
    <2>1. S = {v0, v2, v3}
        BY <1>2
    <2> QED BY <2>1, ParameterFacts
<1>3. CASE v2 \notin S /\ v1 \in S
    <2>1. S = {v0, v1, v3}
        BY <1>3
    <2> QED BY <2>1, ParameterFacts
<1> QED BY <1>1, <1>2, <1>3

LEMMA QuorumNeeds ==
ASSUME NEW S \in Quorums
PROVE  v3 \in S \/ (v2 \in S /\ v1 \in S)
BY ParameterFacts

(**************************************************************************)
(* The effect of castVote for $j < f$: it changes at most the vote of $v$ *)
(* for the selected round, from not cast to now, after which $v$ has      *)
(* voted in that round.                                                   *)
(**************************************************************************)
LEMMA CastVoteFacts ==
ASSUME voteTime \in [HonestValidators -> [Heights -> Int]], now \in Nat,
       NEW v \in HonestValidators, NEW j \in Nat, NEW f \in Nat, j < f, NEW rounds,
       castVote(v, j, f, rounds)
PROVE  /\ Round(j, f) \in Nat /\ Round(j, f) > j
       /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ u = v /\ x = Round(j, f) /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ voteTime'[v][Round(j, f)] >= 0
<1> USE DEF Heights
<1>1. Jump(f - j) \in Nat /\ Jump(f - j) >= 1
    BY JumpType
<1>2. Round(j, f) \in Nat /\ Round(j, f) > j
    BY <1>1 DEF Round
<1> DEFINE r == Round(j, f)
<1> HIDE DEF r
<1>3. voteTime' = IF voteTime[v][r] < 0 THEN [voteTime EXCEPT ![v][r] = now] ELSE voteTime
    BY DEF castVote, r
<1>4. r \in Nat
    BY <1>2 DEF r
<1> QED BY <1>2, <1>3, <1>4 DEF r

(**************************************************************************)
(* A step in which only the honest validator $w$ changes its heights, to  *)
(* the justified height $j$ and the finalized height $f \geq j + 3$, and  *)
(* in which $w$ votes in round $r$ of its round selection and no other    *)
(* vote changes, keeps Parity, Paired, and Current, provided that $w$ is  *)
(* not the other validator of $r$ and, if $w$ is $v0$, that the validator *)
(* of the parity of $r$ has voted in $r$.                                 *)
(**************************************************************************)
LEMMA VoteStep ==
ASSUME LTypes, Parity, Paired, Current,
       NEW w \in HonestValidators, NEW j \in Nat, NEW f \in Nat, f - j >= 3, NEW r, r = Round(j, f),
       bestFinalized' = [bestFinalized EXCEPT ![w] = f],
       bestJustified' = [bestJustified EXCEPT ![w] = j],
       \A u \in HonestValidators : \A x \in Heights :
           \/ voteTime'[u][x] = voteTime[u][x]
           \/ u = w /\ x = r /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now,
       voteTime'[w][r] >= 0,
       Oth(r) /= w,
       w = v0 => voteTime[Dec(r)][r] >= 0
PROVE  Parity' /\ Paired' /\ Current'
<1> USE DEF Heights
<1>1. Parity'
    <2> SUFFICES ASSUME NEW h \in Heights, h >= 3
                 PROVE  ~(voteTime'[Oth(h)][h] >= 0)
        BY DEF Parity, Voted
    <2>1. Oth(h) \in HonestValidators
        BY DecFacts
    <2>2. voteTime[Oth(h)][h] \in Int
        BY <2>1 DEF LTypes
    <2>3. voteTime[Oth(h)][h] < 0
        BY <2>2 DEF Parity, Voted
    <2>4. ~(Oth(h) = w /\ h = r)
        OBVIOUS
    <2>5. voteTime'[Oth(h)][h] = voteTime[Oth(h)][h]
        BY <2>1, <2>4
    <2> QED BY <2>2, <2>3, <2>5
<1>2. Paired'
    <2> SUFFICES ASSUME NEW h \in Heights, h >= 3, voteTime'[v0][h] >= 0
                 PROVE  voteTime'[Dec(h)][h] >= 0
        BY DEF Paired, Voted
    <2>0. Dec(h) \in HonestValidators /\ Dec(h) /= v0 /\ v0 \in HonestValidators
        BY DecFacts, ParameterFacts
    <2>1. CASE voteTime[v0][h] >= 0
        <3>1. voteTime[Dec(h)][h] >= 0
            BY <2>1 DEF Paired, Voted
        <3> QED BY <3>1, <2>0
    <2>2. CASE ~(voteTime[v0][h] >= 0)
        <3>1. w = v0 /\ h = r
            BY <2>2, <2>0
        <3> QED BY <3>1, <2>0
    <2> QED BY <2>1, <2>2
<1>3. Current'
    <2> SUFFICES ASSUME NEW u \in HonestValidators
                 PROVE  /\ bestFinalized'[u] - bestJustified'[u] >= 3
                        /\ voteTime'[u][Round(bestJustified'[u], bestFinalized'[u])] >= 0
        BY DEF Current, Voted
    <2>1. CASE u = w
        BY <2>1 DEF LTypes
    <2>2. CASE u /= w
        <3>1. /\ bestFinalized'[u] = bestFinalized[u] /\ bestJustified'[u] = bestJustified[u]
              /\ bestJustified[u] \in Nat /\ bestFinalized[u] \in Nat
              /\ bestFinalized[u] - bestJustified[u] >= 3
              /\ voteTime[u][Round(bestJustified[u], bestFinalized[u])] >= 0
            BY <2>2 DEF LTypes, Current, Voted
        <3>2. Round(bestJustified[u], bestFinalized[u]) \in Nat
            BY <3>1, JumpType DEF Round
        <3> QED BY <3>1, <3>2, <2>2
    <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3

(**************************************************************************)
(* The inductive step                                                     *)
(**************************************************************************)

(**************************************************************************)
(* FinalizeNext finalizes the height of the current time unit.            *)
(**************************************************************************)
LEMMA FinalizeNextStep ==
ASSUME IndInv, FinalizeNext
PROVE  IndInv'
<1> USE DEF Heights
<1>a. /\ pc = "fin" /\ pc' = "tick"
      /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>
      /\ fin' = fin + 1 /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
      /\ UNCHANGED <<now, bestFinalized, bestJustified, voteTime, fVoteTime>>
    BY DEF FinalizeNext, Finalize
<1>ty. LTypes
    BY DEF IndInv
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>1. LTypes'
    BY <1>ty, <1>a DEF LTypes
<1>2. Control'
    BY <1>l, <1>a DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a DEF Mode, Gap
<1>4. Finality'
    BY <1>l, <1>a, <1>ty DEF Finality, LTypes
<1>5. FinalizedViews'
    BY <1>l, <1>a DEF FinalizedViews
<1>6. JustifiedViews'
    BY <1>l, <1>a DEF JustifiedViews, Dec, Oth
<1>7. FaultyVotes'
    BY <1>l, <1>a DEF FaultyVotes, Last, Two
<1>8. VoteTimes'
    BY <1>l, <1>a DEF VoteTimes, Dec
<1>9. Parity' /\ Paired' /\ Current' /\ Low' /\ High'
    BY <1>l, <1>a DEF Parity, Paired, Current, Low, High, Voted, Dec, Oth
<1>10. Count'
    BY <1>l, <1>a DEF Count, Gap
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF IndInv, LoopInv

(**************************************************************************)
(* Complete records the vote of the faulty validator for $rec + 1$.       *)
(**************************************************************************)
LEMMA CompleteStep ==
ASSUME IndInv, Complete
PROVE  IndInv'
<1> USE DEF Heights
<1>a. /\ pc = "fv" /\ pc' = "fin"
      /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>
      /\ fVoteTime' = [fVoteTime EXCEPT ![v3][rec + 1] = now]
      /\ UNCHANGED <<now, fin, finTime, bestFinalized, bestJustified, voteTime>>
    BY DEF Complete, FaultyVote
<1>ty. LTypes
    BY DEF IndInv
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>1. LTypes'
    BY <1>ty, <1>a, ParameterFacts DEF LTypes
<1>2. Control'
    BY <1>l, <1>a DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a DEF Mode, Gap
<1>4. Finality'
    BY <1>l, <1>a DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a DEF FinalizedViews
<1>6. JustifiedViews'
    BY <1>l, <1>a DEF JustifiedViews, Dec, Oth
<1>7. FaultyVotes'
    BY <1>l, <1>a, <1>ty, ParameterFacts DEF FaultyVotes, Control, Last, Two, LTypes
<1>8. VoteTimes'
    BY <1>l, <1>a DEF VoteTimes, Dec
<1>9. Parity' /\ Paired' /\ Current' /\ Low' /\ High'
    BY <1>l, <1>a DEF Parity, Paired, Current, Low, High, Voted, Dec, Oth
<1>10. Count'
    BY <1>l, <1>a DEF Count, Gap
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF IndInv, LoopInv

(**************************************************************************)
(* RecvV2 and RecvV1 let $v2$ and $v1$ receive the newest receivable      *)
(* height. Each holds a height of its own parity ($v2$ an even, $v1$ an   *)
(* odd one) with a gap of at least 3, so the jump is even and it votes in *)
(* a round of its own parity.                                             *)
(**************************************************************************)
LEMMA RecvV2V1Step ==
ASSUME IndInv, RecvV2 \/ RecvV1
PROVE  IndInv'
<1> USE DEF Heights
<1>v. PICK v \in {v1, v2} : (v = v2 /\ RecvV2) \/ (v = v1 /\ RecvV1)
    BY ParameterFacts
<1>a. /\ pc = (IF v = v2 THEN "rf2" ELSE "rf1") /\ pc' = (IF v = v2 THEN "rf1" ELSE "rf0")
      /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>
      /\ bestFinalized' = [bestFinalized EXCEPT ![v] = now - 1]
      /\ castVote(v, bestJustified[v], now - 1, activeRounds[v])
      /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
    BY <1>v, ParameterFacts DEF RecvV2, RecvV1, ReceiveFinalized
<1>ty. LTypes
    BY DEF IndInv
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>w. v \in HonestValidators /\ v /= v0 /\ v0 \in HonestValidators
    BY ParameterFacts
<1> DEFINE j == bestJustified[v]
           r == Round(j, now - 1)
<1>j. /\ j \in Nat /\ now \in Nat /\ now - 1 \in Nat /\ rec \in Nat
      /\ bestFinalized[v] = now - 2
      /\ now - 2 - j >= 3
    BY <1>ty, <1>l, <1>a, <1>w, ParameterFacts DEF LTypes, FinalizedViews, Current
<1>p. Dec(j) = v
    BY <1>ty, <1>l, <1>a, ParameterFacts DEF LTypes, JustifiedViews, Control, Dec, Oth
<1>cv. /\ r \in Nat /\ r > j
       /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ u = v /\ x = r /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ voteTime'[v][r] >= 0
    <2>1. castVote(v, j, now - 1, activeRounds[v])
        BY <1>a
    <2>2. voteTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
        BY <1>ty DEF LTypes
    <2>3. v \in HonestValidators /\ j \in Nat /\ now - 1 \in Nat /\ j < now - 1
        BY <1>w, <1>j
    <2> QED BY <2>1, <2>2, <2>3, CastVoteFacts
<1>e. Oth(r) /= v
    <2>1. Jump(now - 1 - j) \in Nat /\ Jump(now - 1 - j) % 2 = 0
        BY <1>j, JumpEven
    <2> QED BY <2>1, <1>j, <1>p, DecFacts DEF Round
<1> HIDE DEF r
<1>1. LTypes'
    BY <1>ty, <1>a, <1>cv, <1>j, <1>w DEF LTypes
<1>2. Control'
    BY <1>l, <1>a DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a DEF Mode, Gap
<1>4. Finality'
    BY <1>l, <1>a DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a, <1>ty, <1>w, ParameterFacts DEF FinalizedViews, LTypes
<1>6. JustifiedViews'
    BY <1>l, <1>a DEF JustifiedViews, Dec, Oth
<1>7. FaultyVotes'
    BY <1>l, <1>a DEF FaultyVotes, Last, Two
<1>8. VoteTimes'
    BY <1>l, <1>a, <1>cv, <1>j DEF VoteTimes
<1>9. Parity' /\ Paired' /\ Current'
    <2>1. bestJustified' = [bestJustified EXCEPT ![v] = j]
        BY <1>a, <1>w, <1>ty DEF LTypes
    <2> QED BY <2>1, <1>a, <1>j, <1>w, <1>cv, <1>e, <1>ty, <1>l, VoteStep DEF r
<1>10. Low' /\ High'
    <2>1. \A h \in Heights : voteTime'[v0][h] = voteTime[v0][h]
        BY <1>cv, <1>w
    <2> QED BY <2>1, <1>l, <1>a DEF Low, High, Voted
<1>11. Count'
    BY <1>l, <1>a DEF Count, Gap
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF IndInv, LoopInv

(**************************************************************************)
(* The two cases of RecvV2V1Step.                                         *)
(**************************************************************************)
LEMMA RecvV2Step ==
ASSUME IndInv, RecvV2
PROVE  IndInv'
BY RecvV2V1Step

LEMMA RecvV1Step ==
ASSUME IndInv, RecvV1
PROVE  IndInv'
BY RecvV2V1Step

(**************************************************************************)
(* RecvV0 lets $v0$ receive the newest receivable height. The validator   *)
(* of the parity of $rec$ holds the same height and has received the same *)
(* finalized height, so it has voted in the round that $v0$ votes in.     *)
(**************************************************************************)
LEMMA RecvV0Step ==
ASSUME IndInv, RecvV0
PROVE  IndInv'
<1> USE DEF Heights
<1>a. /\ pc = "rf0" /\ pc' = (IF Last THEN "fv" ELSE "fin")
      /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>
      /\ bestFinalized' = [bestFinalized EXCEPT ![v0] = now - 1]
      /\ castVote(v0, bestJustified[v0], now - 1, activeRounds[v0])
      /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
    BY DEF RecvV0, ReceiveFinalized
<1>ty. LTypes
    BY DEF IndInv
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>v. v0 \in HonestValidators /\ v2 \in HonestValidators /\ v1 \in HonestValidators /\ v0 /= v2 /\ v0 /= v1
    BY ParameterFacts
<1> DEFINE r == Round(rec, now - 1)
           d == Dec(rec)
<1>j. /\ bestJustified[v0] = rec /\ rec \in Nat /\ now \in Nat /\ now - 1 \in Nat
      /\ bestFinalized[v0] = now - 2
      /\ now - 2 - rec >= 3
    BY <1>ty, <1>l, <1>a, <1>v DEF LTypes, FinalizedViews, JustifiedViews, Current
<1>cv. /\ r \in Nat /\ r > rec
       /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ u = v0 /\ x = r /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ voteTime'[v0][r] >= 0
    <2>1. castVote(v0, rec, now - 1, activeRounds[v0])
        BY <1>a, <1>j
    <2>2. voteTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
        BY <1>ty DEF LTypes
    <2>3. v0 \in HonestValidators /\ rec \in Nat /\ now - 1 \in Nat /\ rec < now - 1
        BY <1>v, <1>j
    <2> QED BY <2>1, <2>2, <2>3, CastVoteFacts
<1>d. /\ d \in HonestValidators /\ d /= v0
      /\ voteTime[d][r] >= 0
    <2>1. d \in {v1, v2} /\ d \in HonestValidators /\ d /= v0
        BY <1>j, DecFacts
    <2>2. bestJustified[d] = rec /\ bestFinalized[d] = now - 1
        BY <2>1, <1>l, <1>a DEF JustifiedViews, FinalizedViews
    <2> QED BY <2>1, <2>2, <1>l DEF Current, Voted
<1>e. Dec(r) = d
    <2>1. Jump(now - 1 - rec) \in Nat /\ Jump(now - 1 - rec) % 2 = 0
        BY <1>j, JumpEven
    <2> QED BY <2>1, <1>j, DecFacts DEF Round
<1> HIDE DEF r, d
<1>1. LTypes'
    BY <1>ty, <1>a, <1>cv, <1>j, <1>v DEF LTypes
<1>2. Control'
    BY <1>l, <1>a DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a DEF Mode, Gap
<1>4. Finality'
    BY <1>l, <1>a DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a, <1>ty, <1>v, ParameterFacts DEF FinalizedViews, LTypes
<1>6. JustifiedViews'
    BY <1>l, <1>a DEF JustifiedViews, Dec, Oth
<1>7. FaultyVotes'
    BY <1>l, <1>a DEF FaultyVotes, Last, Two
<1>8. VoteTimes'
    BY <1>l, <1>a, <1>cv, <1>j DEF VoteTimes
<1>9. Parity' /\ Paired' /\ Current'
    <2>1. bestJustified' = [bestJustified EXCEPT ![v0] = rec] /\ Oth(r) /= v0
        BY <1>a, <1>j, <1>v, <1>ty, <1>cv, DecFacts DEF LTypes
    <2> QED BY <2>1, <1>a, <1>j, <1>v, <1>cv, <1>d, <1>e, <1>ty, <1>l, VoteStep DEF r
<1>10. Low' /\ High'
    <2>1. \A h \in Heights : voteTime[v0][h] >= 0 => voteTime'[v0][h] >= 0
        BY <1>cv, <1>v, <1>j
    <2> QED BY <2>1, <1>l, <1>a DEF Low, High, Voted
<1>11. Count'
    BY <1>l, <1>a DEF Count, Gap
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF IndInv, LoopInv

(**************************************************************************)
(* TakeDec lets the validator of the parity of $rec$ receive the          *)
(* justification of $rec$. Its gap is that of $v0$ at the start of the    *)
(* iteration, at least 3, so it votes in a round of the parity of $rec$.  *)
(**************************************************************************)
LEMMA TakeDecStep ==
ASSUME IndInv, TakeDec
PROVE  IndInv'
<1> USE DEF Heights
<1> DEFINE d == Dec(rec)
           r == Round(rec, now - 2)
<1>ty. LTypes
    BY DEF IndInv
<1>a. /\ pc = "rjd" /\ pc' = "rj0"
      /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>
      /\ bestJustified' = [bestJustified EXCEPT ![d] = rec]
      /\ castVote(d, rec, bestFinalized[d], {x \in activeRounds[d] : x > rec})
      /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
    BY DEF TakeDec, ReceiveJustified
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>n. rec \in Nat /\ now \in Nat /\ win \in Nat
    BY <1>ty DEF LTypes
<1>d. /\ d \in {v1, v2} /\ d \in HonestValidators /\ d /= v0 /\ v0 \in HonestValidators
      /\ Oth(rec) \in HonestValidators /\ Oth(rec) /= d
    BY <1>n, DecFacts, ParameterFacts
<1>j. /\ now - 2 \in Nat /\ rec >= 3
      /\ bestFinalized[d] = now - 2
      /\ now - 2 - rec >= 3
    <2>1. ~sec /\ rec >= 3
        BY <1>l, <1>a DEF Control
    <2>2. now - 2 - rec >= 3
        BY <2>1, <1>l, <1>n, <1>ty DEF Mode, Gap, LTypes
    <2>3. bestFinalized[d] = now - 2
        BY <1>d, <1>l, <1>a DEF FinalizedViews
    <2> QED BY <2>1, <2>2, <2>3, <1>n
<1>cv. /\ r \in Nat /\ r > rec
       /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ u = d /\ x = r /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ voteTime'[d][r] >= 0
    <2>1. castVote(d, rec, now - 2, {x \in activeRounds[d] : x > rec})
        BY <1>a, <1>j
    <2>2. voteTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
        BY <1>ty DEF LTypes
    <2>3. d \in HonestValidators /\ rec \in Nat /\ now - 2 \in Nat /\ rec < now - 2
        BY <1>d, <1>j, <1>n
    <2> QED BY <2>1, <2>2, <2>3, CastVoteFacts
<1>e. Oth(r) = Oth(rec)
    <2>1. Jump(now - 2 - rec) \in Nat /\ Jump(now - 2 - rec) % 2 = 0
        BY <1>j, <1>n, JumpEven
    <2> QED BY <2>1, <1>n, DecFacts DEF Round
<1> HIDE DEF r, d
<1>1. LTypes'
    BY <1>ty, <1>a, <1>cv, <1>n, <1>d DEF LTypes
<1>2. Control'
    BY <1>l, <1>a DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a DEF Mode, Gap
<1>4. Finality'
    BY <1>l, <1>a DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a DEF FinalizedViews
<1>6. JustifiedViews'
    <2>1. bestJustified \in [HonestValidators -> Nat]
        BY <1>ty DEF LTypes
    <2>2. /\ bestJustified[v0] = rec - 1 /\ bestJustified[Oth(rec)] = rec - 1
        BY <1>l, <1>a DEF JustifiedViews
    <2>3. /\ bestJustified'[v0] = rec - 1 /\ bestJustified'[Dec(rec)] = rec /\ bestJustified'[Oth(rec)] = rec - 1
        BY <2>1, <2>2, <1>a, <1>d DEF d
    <2> QED BY <2>3, <1>a DEF JustifiedViews
<1>7. FaultyVotes'
    BY <1>l, <1>a DEF FaultyVotes, Last, Two
<1>8. VoteTimes'
    <2>1. \A u \in HonestValidators : \A h \in Heights : voteTime'[u][h] <= now
        BY <1>l, <1>cv, <1>n DEF VoteTimes
    <2>2. voteTime'[v0][rec] = voteTime[v0][rec] /\ voteTime'[d][rec] = voteTime[d][rec]
        BY <1>cv, <1>d, <1>n
    <2> QED BY <2>1, <2>2, <1>l, <1>a DEF VoteTimes, d
<1>9. Parity' /\ Paired' /\ Current'
    <2>1. bestFinalized' = [bestFinalized EXCEPT ![d] = now - 2] /\ Oth(r) /= d
        BY <1>a, <1>j, <1>d, <1>e, <1>ty DEF LTypes
    <2> QED BY <2>1, <1>a, <1>j, <1>n, <1>d, <1>cv, <1>ty, <1>l, VoteStep DEF r
<1>10. Low' /\ High'
    <2>1. \A h \in Heights : voteTime'[v0][h] = voteTime[v0][h]
        BY <1>cv, <1>d
    <2>2. bestJustified'[v0] = bestJustified[v0]
        BY <1>a, <1>d, <1>ty DEF LTypes
    <2> QED BY <2>1, <2>2, <1>l, <1>a DEF Low, High, Voted
<1>11. Count'
    BY <1>l, <1>a DEF Count, Gap
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF IndInv, LoopInv

(**************************************************************************)
(* TakeV0 lets $v0$ receive the justification of $rec$. Its gap lies in   *)
(* $(win, 2 win]$, so it votes in round $rec + win$, which extends the    *)
(* heights it has voted for (Low). If its gap had passed $2 win$ at the   *)
(* height it held, it had voted in round $rec - 1 + 2 win$ there (High).  *)
(**************************************************************************)
LEMMA TakeV0Step ==
ASSUME IndInv, TakeV0
PROVE  IndInv'
<1> USE DEF Heights
<1> DEFINE d == Dec(rec)
           r == Round(rec, now - 2)
<1>ty. LTypes
    BY DEF IndInv
<1>a. /\ pc = "rj0" /\ pc' = "rf2"
      /\ UNCHANGED <<pre, sec, rec, win, hold, hs, iter>>
      /\ bestJustified' = [bestJustified EXCEPT ![v0] = rec]
      /\ castVote(v0, rec, bestFinalized[v0], {x \in activeRounds[v0] : x > rec})
      /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
    BY DEF TakeV0, ReceiveJustified
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>n. rec \in Nat /\ now \in Nat /\ win \in Nat /\ hs \in Nat
    BY <1>ty DEF LTypes
<1>v. v0 \in HonestValidators /\ v2 \in HonestValidators /\ v1 \in HonestValidators /\ v0 /= v2 /\ v0 /= v1
    BY ParameterFacts
<1>j. /\ now - 2 \in Nat /\ rec >= 3
      /\ bestFinalized[v0] = now - 2 /\ bestJustified[v0] = rec - 1
      /\ now - 2 - rec >= 3
      /\ win >= 2 /\ NextPowerOfTwo[win] = win
      /\ win < now - 2 - rec /\ now - 2 - rec <= 2 * win
      /\ hold => now - 2 - rec = 2 * win
    <2>1. ~sec /\ rec >= 3
        BY <1>l, <1>a DEF Control
    <2>2. /\ win >= 2 /\ NextPowerOfTwo[win] = win
          /\ win < now - 2 - rec /\ now - 2 - rec <= 2 * win
          /\ hold => now - 2 - rec = 2 * win
        BY <2>1, <1>l, <1>n, <1>ty DEF Mode, Gap, LTypes
    <2>3. bestFinalized[v0] = now - 2 /\ bestJustified[v0] = rec - 1
        BY <1>l, <1>a DEF FinalizedViews, JustifiedViews
    <2> QED BY <2>1, <2>2, <2>3, <1>n
<1>w. r = rec + win
    <2>1. Jump(now - 2 - rec) = win
        BY <1>j, <1>n, JumpWindow
    <2> QED BY <2>1 DEF Round
<1>cv. /\ r \in Nat /\ r > rec
       /\ voteTime' \in [HonestValidators -> [Heights -> Int]]
       /\ \A u \in HonestValidators : \A x \in Heights :
              \/ voteTime'[u][x] = voteTime[u][x]
              \/ u = v0 /\ x = r /\ voteTime[u][x] < 0 /\ voteTime'[u][x] = now
       /\ voteTime'[v0][r] >= 0
    <2>1. castVote(v0, rec, now - 2, {x \in activeRounds[v0] : x > rec})
        BY <1>a, <1>j
    <2>2. voteTime \in [HonestValidators -> [Heights -> Int]] /\ now \in Nat
        BY <1>ty DEF LTypes
    <2>3. v0 \in HonestValidators /\ rec \in Nat /\ now - 2 \in Nat /\ rec < now - 2
        BY <1>v, <1>j, <1>n
    <2> QED BY <2>1, <2>2, <2>3, CastVoteFacts
<1>d. /\ d \in HonestValidators /\ d /= v0
      /\ voteTime[d][r] >= 0
    <2>1. d \in {v1, v2} /\ d \in HonestValidators /\ d /= v0
        BY <1>n, DecFacts
    <2>2. bestJustified[d] = rec /\ bestFinalized[d] = now - 2
        BY <2>1, <1>l, <1>a DEF JustifiedViews, FinalizedViews
    <2> QED BY <2>1, <2>2, <1>l DEF Current, Voted
<1>e. Dec(r) = d
    <2>1. Jump(now - 2 - rec) \in Nat /\ Jump(now - 2 - rec) % 2 = 0
        BY <1>j, <1>n, JumpEven
    <2> QED BY <2>1, <1>n, DecFacts DEF Round
<1>m. \A h \in Heights : voteTime[v0][h] >= 0 => voteTime'[v0][h] >= 0
    BY <1>cv, <1>v, <1>n
<1>b. bestJustified'[v0] = rec
    BY <1>a, <1>v, <1>ty DEF LTypes
<1> HIDE DEF r, d
<1>1. LTypes'
    BY <1>ty, <1>a, <1>cv, <1>n, <1>v DEF LTypes
<1>2. Control'
    BY <1>l, <1>a DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a DEF Mode, Gap
<1>4. Finality'
    BY <1>l, <1>a DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a DEF FinalizedViews
<1>6. JustifiedViews'
    <2>1. bestJustified \in [HonestValidators -> Nat]
        BY <1>ty DEF LTypes
    <2>2. /\ bestJustified[Dec(rec)] = rec /\ bestJustified[Oth(rec)] = rec - 1
          /\ Dec(rec) \in HonestValidators /\ Oth(rec) \in HonestValidators /\ Dec(rec) /= v0 /\ Oth(rec) /= v0
        BY <1>l, <1>a, <1>n, DecFacts DEF JustifiedViews
    <2>3. /\ bestJustified'[v0] = rec /\ bestJustified'[Dec(rec)] = rec /\ bestJustified'[Oth(rec)] = rec - 1
        BY <2>1, <2>2, <1>a, <1>v
    <2> QED BY <2>3, <1>a DEF JustifiedViews
<1>7. FaultyVotes'
    BY <1>l, <1>a DEF FaultyVotes, Last, Two
<1>8. VoteTimes'
    BY <1>l, <1>a, <1>cv, <1>n DEF VoteTimes
<1>9. Parity' /\ Paired' /\ Current'
    <2>0. bestFinalized \in [HonestValidators -> Nat]
        BY <1>ty DEF LTypes
    <2>1. bestFinalized' = [bestFinalized EXCEPT ![v0] = now - 2]
        BY <2>0, <1>a, <1>j, <1>v
    <2>2. Oth(r) /= v0
        BY <1>cv, DecFacts
    <2> QED BY <2>1, <2>2, <1>a, <1>j, <1>n, <1>v, <1>cv, <1>d, <1>e, <1>ty, <1>l, VoteStep DEF r
<1>10. Low'
    <2> SUFFICES ASSUME NEW h \in Heights, rec < h, h <= rec + win
                 PROVE  voteTime'[v0][h] >= 0
        BY <1>b, <1>a DEF Low, Voted
    <2>1. CASE h <= rec - 1 + win
        <3>1. voteTime[v0][h] >= 0
            BY <2>1, <1>l, <1>j, <1>n DEF Low, Voted
        <3> QED BY <3>1, <1>m
    <2>2. CASE h = rec + win
        BY <2>2, <1>w, <1>cv
    <2> QED BY <2>1, <2>2, <1>n
<1>11. High'
    <2>0. \A h \in Heights : h <= rec - 1 + 2 * win => h <= rec - 2 + 2 * win \/ h = rec - 1 + 2 * win
        <3> SUFFICES ASSUME NEW h \in Nat, h <= rec - 1 + 2 * win
                     PROVE  h <= rec - 2 + 2 * win \/ h = rec - 1 + 2 * win
            OBVIOUS
        <3> QED BY <1>n
    <2> SUFFICES ASSUME hold, NEW h \in Heights, hs + 2 * win <= h, h <= rec - 1 + 2 * win
                 PROVE  voteTime'[v0][h] >= 0
        BY <1>b, <1>a DEF High, Voted
    <2>1. CASE h <= rec - 2 + 2 * win
        <3>1. voteTime[v0][h] >= 0
            BY <2>1, <1>l, <1>j, <1>n DEF High, Voted
        <3> QED BY <3>1, <1>m
    <2>2. CASE h = rec - 1 + 2 * win
        <3>1. NextPowerOfTwo[2 * win] = 2 * win
            BY <1>j, <1>n, NextPowerOfTwoDouble
        <3>2. Jump(now - 2 - (rec - 1)) = 2 * win
            <4>1. 2 * win \in Nat /\ 2 * win >= 1 /\ now - 2 - (rec - 1) \in Nat
                BY <1>j, <1>n
            <4>2. 2 * win < now - 2 - (rec - 1) /\ now - 2 - (rec - 1) <= 2 * (2 * win)
                BY <1>j, <1>n
            <4> QED BY <3>1, <4>1, <4>2, JumpWindow
        <3>3. Round(rec - 1, now - 2) = rec - 1 + 2 * win
            BY <3>2 DEF Round
        <3>4. voteTime[v0][Round(rec - 1, now - 2)] >= 0
            BY <1>l, <1>j, <1>v DEF Current, Voted
        <3>5. voteTime[v0][h] >= 0
            BY <2>2, <3>3, <3>4
        <3> QED BY <3>5, <1>m
    <2> QED BY <2>0, <2>1, <2>2
<1>12. Count'
    BY <1>l, <1>a DEF Count, Gap
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv, LoopInv

(**************************************************************************)
(* SecondUnit advances time within an iteration of two time units. No     *)
(* validator has taken its receive step of the new time unit yet.         *)
(**************************************************************************)
LEMMA SecondUnitStep ==
ASSUME IndInv, SecondUnit
PROVE  IndInv'
<1> USE DEF Heights
<1>a. /\ pc = "tick" /\ pc' = "rf2" /\ ~Last /\ sec' = TRUE
      /\ UNCHANGED <<pre, rec, win, hold, hs, iter>>
      /\ now' = now + 1
      /\ UNCHANGED <<fin, finTime, bestFinalized, bestJustified, voteTime, fVoteTime>>
    BY DEF SecondUnit, Tick
<1>ty. LTypes
    BY DEF IndInv
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>n. /\ now \in Nat /\ rec \in Nat /\ win \in Nat /\ hs \in Nat /\ iter \in Nat
      /\ sec \in BOOLEAN /\ hold \in BOOLEAN
    BY <1>ty DEF LTypes
<1>s. sec = FALSE /\ Two
    BY <1>a, <1>n DEF Last
<1>g. Gap' = Gap
    BY <1>a, <1>s, <1>n DEF Gap
<1>1. LTypes'
    BY <1>ty, <1>a DEF LTypes
<1>2. Control'
    BY <1>l, <1>a, <1>s DEF Control, Last, Two
<1>3. Mode'
    BY <1>l, <1>a, <1>g DEF Mode
<1>4. Finality'
    BY <1>l, <1>a, <1>n DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a, <1>n DEF FinalizedViews
<1>6. JustifiedViews'
    BY <1>l, <1>a DEF JustifiedViews, Dec, Oth
<1>7. FaultyVotes'
    BY <1>l, <1>a, <1>s, <1>n DEF FaultyVotes, Last, Two
<1>8. VoteTimes'
    BY <1>l, <1>a, <1>n, <1>ty DEF VoteTimes, LTypes
<1>9. Parity' /\ Paired' /\ Current' /\ Low' /\ High'
    BY <1>l, <1>a DEF Parity, Paired, Current, Low, High, Voted, Dec, Oth
<1>10. Count'
    BY <1>l, <1>a, <1>g DEF Count
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10 DEF IndInv, LoopInv

(**************************************************************************)
(* NextIteration advances time and starts the iteration for $rec + 1$,    *)
(* whose justification proof the faulty validator has just completed. An  *)
(* iteration of two time units raises the gap by one. If the gap of $v0$  *)
(* has just passed $2 win$, $hold$ becomes true, and no height above $hs$ *)
(* has been handed out yet. When $win - 1$ of them have been, $v0$ has    *)
(* voted in round $j + 2 win$ from each of the $win$ heights $j$ from     *)
(* $hs$ to $rec$ (High, and Current for $rec$), which continues the       *)
(* heights of Low, so Low holds for $2 win$.                              *)
(**************************************************************************)
LEMMA NextIterationStep ==
ASSUME IndInv, NextIteration
PROVE  IndInv'
<1> USE DEF Heights
<1>a. /\ pc = "tick" /\ pc' = "rjd" /\ Last /\ sec' = FALSE
      /\ rec' = rec + 1 /\ iter' = iter + 1 /\ pre' = pre
      /\ hold' = (IF hold THEN rec - hs /= win - 1 ELSE bestFinalized[v0] - bestJustified[v0] = 2 * win + 1)
      /\ hs' = (IF hold THEN hs ELSE rec)
      /\ win' = (IF hold /\ rec - hs = win - 1 THEN 2 * win ELSE win)
      /\ now' = now + 1
      /\ UNCHANGED <<fin, finTime, bestFinalized, bestJustified, voteTime, fVoteTime>>
    BY DEF NextIteration, Tick
<1>ty. LTypes
    BY DEF IndInv
<1>l. /\ Control /\ Mode /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ VoteTimes
      /\ Parity /\ Paired /\ Current /\ Low /\ High /\ Count
    BY <1>a DEF IndInv, LoopInv
<1>n. /\ now \in Nat /\ rec \in Nat /\ win \in Nat /\ hs \in Nat /\ iter \in Nat
      /\ sec \in BOOLEAN /\ hold \in BOOLEAN
    BY <1>ty DEF LTypes
<1>v. v0 \in HonestValidators
    BY ParameterFacts
<1>f. /\ bestFinalized[v0] = now - 1 /\ bestJustified[v0] = rec
      /\ rec >= 3 /\ win >= 2 /\ NextPowerOfTwo[win] = win
    BY <1>l, <1>a DEF FinalizedViews, JustifiedViews, Control, Mode
<1>g. Gap' = now - 2 - rec
    BY <1>a, <1>n DEF Gap
<1>A. hold = FALSE => /\ win < now - 3 - rec /\ now - 3 - rec <= 2 * win - 1
                      /\ iter <= now - 3 - rec + win
                      /\ hold' = (now - 3 - rec = 2 * win - 1) /\ hs' = rec /\ win' = win
    <2> SUFFICES ASSUME hold = FALSE
                 PROVE  /\ win < now - 3 - rec /\ now - 3 - rec <= 2 * win - 1
                        /\ iter <= now - 3 - rec + win
                        /\ hold' = (now - 3 - rec = 2 * win - 1) /\ hs' = rec /\ win' = win
        OBVIOUS
    <2>1. sec = TRUE
        BY <1>a, <1>n DEF Last, Two
    <2>2. Gap = now - 3 - rec
        BY <2>1, <1>n DEF Gap
    <2>3. win < Gap /\ Gap <= 2 * win - 1 /\ iter <= Gap + win
        BY <1>l DEF Mode, Count
    <2>4. hold' = (now - 1 - rec = 2 * win + 1) /\ hs' = rec /\ win' = win
        BY <1>a, <1>f
    <2> QED BY <2>2, <2>3, <2>4, <1>n
<1>B. hold = TRUE /\ rec - hs = win - 1 => /\ now - 3 - rec = 2 * win
                                           /\ iter <= 4 * win - 2
                                           /\ hold' = FALSE /\ hs' = hs /\ win' = 2 * win
    <2> SUFFICES ASSUME hold = TRUE, rec - hs = win - 1
                 PROVE  /\ now - 3 - rec = 2 * win
                        /\ iter <= 4 * win - 2
                        /\ hold' = FALSE /\ hs' = hs /\ win' = 2 * win
        OBVIOUS
    <2>1. sec = TRUE
        BY <1>a, <1>n DEF Last, Two
    <2>2. Gap = now - 3 - rec
        BY <2>1, <1>n DEF Gap
    <2>3. Gap = 2 * win /\ iter <= 3 * win + (rec - hs) - 1
        BY <1>l DEF Mode, Count
    <2>4. hold' = FALSE /\ hs' = hs /\ win' = 2 * win
        BY <1>a
    <2> QED BY <2>2, <2>3, <2>4, <1>n
<1>C. hold = TRUE /\ rec - hs /= win - 1 => /\ now - 2 - rec = 2 * win
                                            /\ 1 <= rec - hs /\ rec - hs <= win - 2
                                            /\ iter <= 3 * win + (rec - hs) - 1
                                            /\ hold' = TRUE /\ hs' = hs /\ win' = win
    <2> SUFFICES ASSUME hold = TRUE, rec - hs /= win - 1
                 PROVE  /\ now - 2 - rec = 2 * win
                        /\ 1 <= rec - hs /\ rec - hs <= win - 2
                        /\ iter <= 3 * win + (rec - hs) - 1
                        /\ hold' = TRUE /\ hs' = hs /\ win' = win
        OBVIOUS
    <2>1. sec = FALSE
        BY <1>l, <1>n DEF Control, Two
    <2>2. Gap = now - 2 - rec
        BY <2>1, <1>n DEF Gap
    <2>3. Gap = 2 * win /\ 1 <= rec - hs /\ rec - hs <= win - 1 /\ iter <= 3 * win + (rec - hs) - 1
        BY <1>l DEF Mode, Count
    <2>4. hold' = TRUE /\ hs' = hs /\ win' = win
        BY <1>a
    <2> QED BY <2>2, <2>3, <2>4, <1>n
<1>h. hold' \in BOOLEAN /\ hs' \in Nat /\ win' \in Nat
    BY <1>a, <1>n
<1>1. LTypes'
    BY <1>h, <1>ty, <1>a, <1>n DEF LTypes
<1>2. Control'
    BY <1>l, <1>a, <1>n DEF Control, Last, Two
<1>3. Mode'
    <2>1. win' >= 2 /\ NextPowerOfTwo[win'] = win'
        <3>1. NextPowerOfTwo[2 * win] = 2 * win
            BY <1>f, <1>n, NextPowerOfTwoDouble
        <3> QED BY <3>1, <1>a, <1>f, <1>n
    <2>2. hold' = FALSE => win' < Gap' /\ Gap' <= 2 * win' - 1
        BY <1>A, <1>B, <1>C, <1>g, <1>n, <1>h
    <2>3. hold' = TRUE => Gap' = 2 * win' /\ 1 <= rec' - hs' /\ rec' - hs' <= win' - 1
        BY <1>A, <1>B, <1>C, <1>g, <1>n, <1>h, <1>a, <1>f
    <2> QED BY <2>1, <2>2, <2>3, <1>h DEF Mode
<1>4. Finality'
    BY <1>l, <1>a, <1>n DEF Finality
<1>5. FinalizedViews'
    BY <1>l, <1>a, <1>n DEF FinalizedViews
<1>6. JustifiedViews'
    <2>1. Dec(rec + 1) = Oth(rec) /\ Oth(rec + 1) = Dec(rec)
        BY <1>n, DecFacts
    <2>2. bestJustified[v0] = rec /\ bestJustified[Dec(rec)] = rec /\ bestJustified[Oth(rec)] = rec - 1
        BY <1>l, <1>a DEF JustifiedViews
    <2> QED BY <2>1, <2>2, <1>a, <1>n DEF JustifiedViews
<1>7. FaultyVotes'
    <2>1. /\ fVoteTime[v3][rec + 1] = now
          /\ \A h \in Heights : h > rec + 1 => fVoteTime[v3][h] < 0
        BY <1>l, <1>a DEF FaultyVotes
    <2>2. rec + 2 \in Heights /\ rec + 2 > rec + 1
        BY <1>n
    <2> QED BY <2>1, <2>2, <1>a, <1>n DEF FaultyVotes
<1>8. VoteTimes'
    <2>1. \A u \in HonestValidators : \A h \in Heights : voteTime[u][h] <= now /\ voteTime[u][h] \in Int
        BY <1>l, <1>ty DEF VoteTimes, LTypes
    <2>2. Dec(rec + 1) \in HonestValidators /\ rec + 1 \in Heights
        BY <1>n, DecFacts
    <2> QED BY <2>1, <2>2, <1>v, <1>a, <1>n DEF VoteTimes
<1>9. Parity' /\ Paired' /\ Current'
    BY <1>l, <1>a DEF Parity, Paired, Current, Voted, Dec, Oth
<1>10. Low'
    <2>1. \A h \in Heights : rec < h /\ h <= rec + win => voteTime[v0][h] >= 0
        BY <1>l, <1>f DEF Low, Voted
    <2>2. hold = TRUE /\ rec - hs = win - 1 =>
              \A h \in Heights : rec + win < h /\ h <= rec + 2 * win => voteTime[v0][h] >= 0
        <3> SUFFICES ASSUME hold = TRUE, rec - hs = win - 1
                     PROVE  \A h \in Heights : rec + win < h /\ h <= rec + 2 * win => voteTime[v0][h] >= 0
            OBVIOUS
        <3>1. \A h \in Heights : hs + 2 * win <= h /\ h <= rec - 1 + 2 * win => voteTime[v0][h] >= 0
            BY <1>l, <1>f DEF High, Voted
        <3>2. now - 3 - rec = 2 * win
            BY <1>B
        <3>3. NextPowerOfTwo[2 * win] = 2 * win
            BY <1>f, <1>n, NextPowerOfTwoDouble
        <3>4. Jump(now - 1 - rec) = 2 * win
            <4>1. 2 * win \in Nat /\ 2 * win >= 1 /\ now - 1 - rec \in Nat
                BY <3>2, <1>f, <1>n
            <4>2. 2 * win < now - 1 - rec /\ now - 1 - rec <= 2 * (2 * win)
                BY <3>2, <1>f, <1>n
            <4> QED BY <3>3, <4>1, <4>2, JumpWindow
        <3>5. Round(rec, now - 1) = rec + 2 * win
            BY <3>4 DEF Round
        <3>6. voteTime[v0][rec + 2 * win] >= 0
            BY <3>5, <1>l, <1>f, <1>v DEF Current, Voted
        <3>7. \A h \in Heights : rec + win < h /\ h <= rec + 2 * win =>
                  (hs + 2 * win <= h /\ h <= rec - 1 + 2 * win) \/ h = rec + 2 * win
            BY <1>n
        <3> QED BY <3>1, <3>6, <3>7
    <2>3. \A h \in Heights : rec < h /\ h <= rec + win' => voteTime[v0][h] >= 0
        <3>1. win' = win \/ (hold = TRUE /\ rec - hs = win - 1 /\ win' = 2 * win)
            BY <1>a, <1>n
        <3>2. \A h \in Heights : h <= rec + 2 * win => h <= rec + win \/ (rec + win < h /\ h <= rec + 2 * win)
            BY <1>n
        <3> QED BY <3>1, <3>2, <2>1, <2>2
    <2> QED BY <2>3, <1>f, <1>a DEF Low, Voted
<1>11. High'
    <2>1. hold' = TRUE => \A h \in Heights : hs' + 2 * win' <= h /\ h <= rec - 1 + 2 * win' => voteTime[v0][h] >= 0
        <3> SUFFICES ASSUME hold' = TRUE
                     PROVE  \A h \in Heights : hs' + 2 * win' <= h /\ h <= rec - 1 + 2 * win' => voteTime[v0][h] >= 0
            OBVIOUS
        <3>1. CASE hold = FALSE
            <4>1. hs' = rec /\ win' = win
                BY <3>1, <1>A
            <4> QED BY <4>1, <1>n
        <3>2. CASE hold = TRUE
            <4>1. hs' = hs /\ win' = win
                BY <3>2, <1>B, <1>C, <1>n
            <4>2. \A h \in Heights : hs + 2 * win <= h /\ h <= rec - 1 + 2 * win => voteTime[v0][h] >= 0
                BY <3>2, <1>l, <1>f DEF High, Voted
            <4> QED BY <4>1, <4>2
        <3> QED BY <3>1, <3>2, <1>n
    <2> QED BY <2>1, <1>f, <1>a, <1>h DEF High, Voted
<1>12. Count'
    <2>1. hold' = FALSE => iter' <= Gap' + win'
        BY <1>A, <1>B, <1>C, <1>g, <1>n, <1>h, <1>a
    <2>2. hold' = TRUE => iter' <= 3 * win' + (rec' - hs') - 1
        BY <1>A, <1>B, <1>C, <1>g, <1>n, <1>h, <1>a
    <2> QED BY <2>1, <2>2, <1>h DEF Count
<1> QED BY <1>a, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12 DEF IndInv, LoopInv

(**************************************************************************)
(* A step of the prefix leads from the state after $pre$ steps to the     *)
(* state after $pre + 1$ steps, and the state after all 33 steps          *)
(* satisfies the invariant of the iterations for $rec = 3$ and $win = 2$. *)
(* One case for each step.                                                *)
(**************************************************************************)
LEMMA PrefixStepLemma ==
ASSUME IndInv, Prefix
PROVE  IndInv'
<1> USE DEF Heights
<1>a. /\ pc = "pre" /\ pre \in 0..32 /\ PrefixStep(pre)
      /\ pre' = pre + 1 /\ pc' = (IF pre = 32 THEN "rjd" ELSE "pre")
      /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    BY DEF Prefix
<1>ty. LTypes
    BY DEF IndInv
<1>p. /\ PrefixState(pre)
      /\ sec = FALSE /\ rec = 3 /\ win = 2 /\ hold = FALSE /\ hs = 0 /\ iter = 0
    BY <1>a DEF IndInv, PrefixInv
<1>m. /\ now \in Nat /\ fin \in Nat
      /\ finTime \in [Nat -> Nat]
      /\ bestFinalized \in [{v0, v1, v2} -> Nat]
      /\ bestJustified \in [{v0, v1, v2} -> Nat]
      /\ voteTime \in [{v0, v1, v2} -> [Nat -> Int]]
      /\ fVoteTime \in [{v3} -> [Nat -> Int]]
      /\ v0 /= v2 /\ v0 /= v1 /\ v2 /= v1
    BY <1>ty, ParameterFacts DEF LTypes
<1>dm. /\ DOMAIN bestFinalized = {v0, v1, v2} /\ DOMAIN bestJustified = {v0, v1, v2}
       /\ DOMAIN voteTime = {v0, v1, v2} /\ \A u \in {v0, v1, v2} : DOMAIN voteTime[u] = Nat
       /\ v0 /= v2 /\ v0 /= v1 /\ v2 /= v1
    BY <1>m
<1>t. LTypes'
    <2>c. /\ pc' \in {"pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"} /\ pre' \in 0..33
          /\ sec' \in BOOLEAN /\ rec' \in Nat /\ win' \in Nat /\ hold' \in BOOLEAN /\ hs' \in Nat /\ iter' \in Nat
        BY <1>a, <1>ty DEF LTypes
    <2>1. CASE Tick \/ Finalize
        <3>1. CASE Tick
            BY <3>1, <1>ty, <1>a DEF Tick, LTypes
        <3>2. CASE Finalize
            <4>1. /\ fin' \in Nat /\ finTime' \in [Heights -> Nat]
                  /\ UNCHANGED <<now, bestFinalized, bestJustified, voteTime, fVoteTime>>
                BY <3>2, <1>m DEF Finalize
            <4> QED BY <4>1, <2>c, <1>ty DEF LTypes
        <3> QED BY <2>1, <3>1, <3>2
    <2>2. CASE \E v \in HonestValidators, h \in Nat : ReceiveFinalized(v, h) \/ ReceiveJustified(v, h)
        <3>1. PICK v \in HonestValidators, h \in Nat : ReceiveFinalized(v, h) \/ ReceiveJustified(v, h)
            BY <2>2
        <3>2. CASE ReceiveFinalized(v, h)
            <4>1. bestFinalized' \in [HonestValidators -> Nat]
                BY <3>2, <1>ty DEF ReceiveFinalized, LTypes
            <4>2. voteTime' \in [HonestValidators -> [Heights -> Int]]
                <5>1. voteTime' = voteTime \/ voteTime' = [voteTime EXCEPT ![v][Round(bestJustified[v], h)] = now]
                    BY <3>2 DEF ReceiveFinalized, castVote
                <5> QED BY <5>1, <1>m, ParameterFacts
            <4>3. UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
                BY <3>2 DEF ReceiveFinalized
            <4> QED BY <4>1, <4>2, <4>3, <2>c, <1>ty DEF LTypes
        <3>3. CASE ReceiveJustified(v, h)
            <4>1. bestJustified' \in [HonestValidators -> Nat]
                BY <3>3, <1>ty DEF ReceiveJustified, LTypes
            <4>2. voteTime' \in [HonestValidators -> [Heights -> Int]]
                BY <3>3, <1>m, ParameterFacts DEF ReceiveJustified, castVote
            <4>3. UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
                BY <3>3 DEF ReceiveJustified
            <4> QED BY <4>1, <4>2, <4>3, <2>c, <1>ty DEF LTypes
        <3> QED BY <3>1, <3>2, <3>3
    <2>3. CASE \E h \in Nat : FaultyVote(v3, h)
        BY <2>3, <1>ty, <1>a, ParameterFacts DEF FaultyVote, LTypes
    <2> QED BY <2>1, <2>2, <2>3, <1>a, ParameterFacts DEF PrefixStep
<1>s. pre /= 32 /\ PrefixState(pre)' => IndInv'
    BY <1>a, <1>p, <1>t DEF IndInv, PrefixInv
<1>u. UNCHANGED <<bestFinalized, bestJustified, voteTime, fVoteTime>> =>
          /\ \A a0, a1, a2, b0, b1, b2 : PViews(a0, a1, a2, b0, b1, b2)' <=> PViews(a0, a1, a2, b0, b1, b2)
          /\ \A t1, t2, t3, t4 : PVotes0(t1, t2, t3, t4)' <=> PVotes0(t1, t2, t3, t4)
          /\ \A t2, t4 : PVotes2(t2, t4)' <=> PVotes2(t2, t4)
          /\ \A t1, t2, t3, t5 : PVotes1(t1, t2, t3, t5)' <=> PVotes1(t1, t2, t3, t5)
          /\ \A t1, t3 : PFaulty(t1, t3)' <=> PFaulty(t1, t3)
    BY DEF PViews, PVotes0, PVotes2, PVotes1, PFaulty
<1>tk. CASE pre \in {0, 2, 4, 6, 13, 19, 26}
    <2>1. /\ now' = now + 1
          /\ UNCHANGED <<fin, finTime, bestFinalized, bestJustified, voteTime, fVoteTime>>
        BY <1>tk, <1>a DEF PrefixStep, Tick
    <2>2. \A t, f : PClock(t, f) => PClock(t + 1, f)'
        BY <2>1 DEF PClock
    <2>8. PrefixState(pre)'
        BY <1>tk, <1>p, <1>a, <1>u, <2>1, <2>2 DEF PrefixState
    <2> QED BY <1>tk, <2>8, <1>s
<1>fz. CASE pre \in {1, 3, 5, 12, 18, 25, 31}
    <2>1. /\ fin' = fin + 1 /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
          /\ UNCHANGED <<now, bestFinalized, bestJustified, voteTime, fVoteTime>>
        BY <1>fz, <1>a DEF PrefixStep, Finalize
    <2>2. \A t : PClock(t, t - 1) => PClock(t, t)'
        BY <2>1, <1>m DEF PClock
    <2>8. PrefixState(pre)'
        BY <1>fz, <1>p, <1>a, <1>u, <2>1, <2>2 DEF PrefixState
    <2> QED BY <1>fz, <2>8, <1>s
<1>8. CASE pre = 7
    <2>s. PClock(4, 3) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>8, <1>p DEF PrefixState
    <2>j. bestJustified[v0] = 0 /\ voteTime[v0][1] = -1
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(0, 2) = 1
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v0] = 2]
          /\ voteTime' = [voteTime EXCEPT ![v0][1] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>8, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        <3>1. PClock(4, 3)'
            BY <2>s, <2>1, <1>dm DEF PClock
        <3>2. PViews(2, 0, 0, 0, 0, 0)'
            BY <2>s, <2>1, <1>dm DEF PViews
        <3>3. PVotes0(4, -1, -1, -1)'
            BY <2>s, <2>1, <1>dm DEF PClock, PVotes0
        <3>4. PVotes2(-1, -1)'
            BY <2>s, <2>1, <1>dm DEF PVotes2
        <3>5. PVotes1(-1, -1, -1, -1)'
            BY <2>s, <2>1, <1>dm DEF PVotes1
        <3>6. PFaulty(-1, -1)'
            BY <2>s, <2>1, <1>dm DEF PFaulty
        <3> QED BY <1>8, <1>a, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF PrefixState
    <2> QED BY <1>8, <2>8, <1>s
<1>9. CASE pre = 8
    <2>s. PClock(4, 3) /\ PViews(2, 0, 0, 0, 0, 0) /\ PVotes0(4, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>9, <1>p DEF PrefixState
    <2>j. bestJustified[v0] = 0 /\ voteTime[v0][2] = -1
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(0, 3) = 2
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v0] = 3]
          /\ voteTime' = [voteTime EXCEPT ![v0][2] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>9, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>9, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>9, <2>8, <1>s
<1>10. CASE pre = 9
    <2>s. PClock(4, 3) /\ PViews(3, 0, 0, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>10, <1>p DEF PrefixState
    <2>j. bestJustified[v2] = 0 /\ voteTime[v2][2] = -1
        BY <2>s DEF PViews, PVotes2
    <2>r. Round(0, 3) = 2
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v2] = 3]
          /\ voteTime' = [voteTime EXCEPT ![v2][2] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>10, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        <3>1. /\ PClock(4, 3)' /\ PViews(3, 0, 3, 0, 0, 0)' /\ PVotes0(4, 4, -1, -1)'
              /\ PVotes2(4, -1)' /\ PVotes1(-1, -1, -1, -1)' /\ PFaulty(-1, -1)'
            BY <2>s, <2>1, <1>m, <1>a DEF PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
        <3> QED BY <1>10, <1>a, <3>1 DEF PrefixState
    <2> QED BY <1>10, <2>8, <1>s
<1>11. CASE pre = 10
    <2>s. PClock(4, 3) /\ PViews(3, 0, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>11, <1>p DEF PrefixState
    <2>j. bestJustified[v1] = 0 /\ voteTime[v1][1] = -1
        BY <2>s DEF PViews, PVotes1
    <2>r. Round(0, 2) = 1
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v1] = 2]
          /\ voteTime' = [voteTime EXCEPT ![v1][1] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>11, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        <3>1. PClock(4, 3)'
            BY <2>s, <2>1, <1>dm DEF PClock
        <3>2. PViews(3, 2, 3, 0, 0, 0)'
            BY <2>s, <2>1, <1>dm DEF PViews
        <3>3. PVotes0(4, 4, -1, -1)'
            BY <2>s, <2>1, <1>dm DEF PVotes0
        <3>4. PVotes2(4, -1)'
            BY <2>s, <2>1, <1>dm DEF PVotes2
        <3>5. PVotes1(4, -1, -1, -1)'
            BY <2>s, <2>1, <1>dm DEF PClock, PVotes1
        <3>6. PFaulty(-1, -1)'
            BY <2>s, <2>1, <1>dm DEF PFaulty
        <3> QED BY <1>11, <1>a, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF PrefixState
    <2> QED BY <1>11, <2>8, <1>s
<1>12. CASE pre = 11
    <2>s. PClock(4, 3) /\ PViews(3, 2, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>12, <1>p DEF PrefixState
    <2>1. /\ fVoteTime' = [fVoteTime EXCEPT ![v3][1] = now]
          /\ UNCHANGED <<now, fin, finTime, bestFinalized, bestJustified, voteTime>>
        BY <1>12, <1>a DEF PrefixStep, FaultyVote
    <2>8. PrefixState(pre)'
        BY <1>12, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>12, <2>8, <1>s
<1>15. CASE pre = 14
    <2>s. PClock(5, 4) /\ PViews(3, 2, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, -1, -1, -1) /\ PFaulty(4, -1)
        BY <1>15, <1>p DEF PrefixState
    <2>j. bestJustified[v1] = 0 /\ voteTime[v1][2] = -1
        BY <2>s DEF PViews, PVotes1
    <2>r. Round(0, 4) = 2
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v1] = 4]
          /\ voteTime' = [voteTime EXCEPT ![v1][2] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>15, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>15, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>15, <2>8, <1>s
<1>16. CASE pre = 15
    <2>s. PClock(5, 4) /\ PViews(3, 4, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, -1, -1) /\ PFaulty(4, -1)
        BY <1>16, <1>p DEF PrefixState
    <2>j. bestFinalized[v1] = 4 /\ voteTime[v1][3] = -1
        BY <2>s DEF PViews, PVotes1
    <2>r. Round(1, 4) = 3
        BY SmallJumps DEF Round
    <2>1. /\ bestJustified' = [bestJustified EXCEPT ![v1] = 1]
          /\ voteTime' = [voteTime EXCEPT ![v1][3] = now]
          /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
        BY <1>16, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveJustified, castVote
    <2>8. PrefixState(pre)'
        <3>1. PClock(5, 4)'
            BY <2>s, <2>1, <1>dm DEF PClock
        <3>2. PViews(3, 4, 3, 0, 1, 0)'
            BY <2>s, <2>1, <1>dm DEF PViews
        <3>3. PVotes0(4, 4, -1, -1)'
            BY <2>s, <2>1, <1>dm DEF PVotes0
        <3>4. PVotes2(4, -1)'
            BY <2>s, <2>1, <1>dm DEF PVotes2
        <3>5. PVotes1(4, 5, 5, -1)'
            BY <2>s, <2>1, <1>dm DEF PClock, PVotes1
        <3>6. PFaulty(4, -1)'
            BY <2>s, <2>1, <1>dm DEF PFaulty
        <3> QED BY <1>16, <1>a, <3>1, <3>2, <3>3, <3>4, <3>5, <3>6 DEF PrefixState
    <2> QED BY <1>16, <2>8, <1>s
<1>17. CASE pre = 16
    <2>s. PClock(5, 4) /\ PViews(3, 4, 3, 0, 1, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>17, <1>p DEF PrefixState
    <2>j. bestFinalized[v0] = 3 /\ voteTime[v0][2] = 4
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(1, 3) = 2
        BY SmallJumps DEF Round
    <2>1. /\ bestJustified' = [bestJustified EXCEPT ![v0] = 1]
          /\ voteTime' = voteTime
          /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
        BY <1>17, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveJustified, castVote
    <2>8. PrefixState(pre)'
        BY <1>17, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>17, <2>8, <1>s
<1>18. CASE pre = 17
    <2>s. PClock(5, 4) /\ PViews(3, 4, 3, 1, 1, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>18, <1>p DEF PrefixState
    <2>j. bestJustified[v0] = 1 /\ voteTime[v0][3] = -1
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(1, 4) = 3
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v0] = 4]
          /\ voteTime' = [voteTime EXCEPT ![v0][3] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>18, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>18, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>18, <2>8, <1>s
<1>21. CASE pre = 20
    <2>s. PClock(6, 5) /\ PViews(4, 4, 3, 1, 1, 0) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>21, <1>p DEF PrefixState
    <2>j. bestJustified[v2] = 0 /\ voteTime[v2][4] = -1
        BY <2>s DEF PViews, PVotes2
    <2>r. Round(0, 5) = 4
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v2] = 5]
          /\ voteTime' = [voteTime EXCEPT ![v2][4] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>21, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>21, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>21, <2>8, <1>s
<1>22. CASE pre = 21
    <2>s. PClock(6, 5) /\ PViews(4, 4, 5, 1, 1, 0) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>22, <1>p DEF PrefixState
    <2>j. bestFinalized[v2] = 5 /\ voteTime[v2][4] = 6
        BY <2>s DEF PViews, PVotes2
    <2>r. Round(2, 5) = 4
        BY SmallJumps DEF Round
    <2>1. /\ bestJustified' = [bestJustified EXCEPT ![v2] = 2]
          /\ voteTime' = voteTime
          /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
        BY <1>22, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveJustified, castVote
    <2>8. PrefixState(pre)'
        BY <1>22, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>22, <2>8, <1>s
<1>23. CASE pre = 22
    <2>s. PClock(6, 5) /\ PViews(4, 4, 5, 1, 1, 2) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>23, <1>p DEF PrefixState
    <2>j. bestFinalized[v0] = 4 /\ voteTime[v0][3] = 5
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(2, 4) = 3
        BY SmallJumps DEF Round
    <2>1. /\ bestJustified' = [bestJustified EXCEPT ![v0] = 2]
          /\ voteTime' = voteTime
          /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime>>
        BY <1>23, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveJustified, castVote
    <2>8. PrefixState(pre)'
        BY <1>23, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>23, <2>8, <1>s
<1>24. CASE pre = 23
    <2>s. PClock(6, 5) /\ PViews(4, 4, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>24, <1>p DEF PrefixState
    <2>j. bestJustified[v0] = 2 /\ voteTime[v0][4] = -1
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(2, 5) = 4
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v0] = 5]
          /\ voteTime' = [voteTime EXCEPT ![v0][4] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>24, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>24, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>24, <2>8, <1>s
<1>25. CASE pre = 24
    <2>s. PClock(6, 5) /\ PViews(5, 4, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>25, <1>p DEF PrefixState
    <2>j. bestJustified[v1] = 1 /\ voteTime[v1][3] = 5
        BY <2>s DEF PViews, PVotes1
    <2>r. Round(1, 5) = 3
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v1] = 5]
          /\ voteTime' = voteTime
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>25, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>25, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>25, <2>8, <1>s
<1>28. CASE pre = 27
    <2>s. PClock(7, 6) /\ PViews(5, 5, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>28, <1>p DEF PrefixState
    <2>j. bestJustified[v2] = 2 /\ voteTime[v2][4] = 6
        BY <2>s DEF PViews, PVotes2
    <2>r. Round(2, 6) = 4
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v2] = 6]
          /\ voteTime' = voteTime
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>28, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>28, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>28, <2>8, <1>s
<1>29. CASE pre = 28
    <2>s. PClock(7, 6) /\ PViews(5, 5, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>29, <1>p DEF PrefixState
    <2>j. bestJustified[v1] = 1 /\ voteTime[v1][5] = -1
        BY <2>s DEF PViews, PVotes1
    <2>r. Round(1, 6) = 5
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v1] = 6]
          /\ voteTime' = [voteTime EXCEPT ![v1][5] = now]
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>29, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        <3>1. /\ PClock(7, 6)' /\ PViews(5, 6, 6, 2, 1, 2)' /\ PVotes0(4, 4, 5, 6)'
              /\ PVotes2(4, 6)' /\ PVotes1(4, 5, 5, 7)' /\ PFaulty(4, -1)'
            BY <2>s, <2>1, <1>m, <1>a DEF PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
        <3> QED BY <1>29, <1>a, <3>1 DEF PrefixState
    <2> QED BY <1>29, <2>8, <1>s
<1>30. CASE pre = 29
    <2>s. PClock(7, 6) /\ PViews(5, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, -1)
        BY <1>30, <1>p DEF PrefixState
    <2>j. bestJustified[v0] = 2 /\ voteTime[v0][4] = 6
        BY <2>s DEF PViews, PVotes0
    <2>r. Round(2, 6) = 4
        BY SmallJumps DEF Round
    <2>1. /\ bestFinalized' = [bestFinalized EXCEPT ![v0] = 6]
          /\ voteTime' = voteTime
          /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime>>
        BY <1>30, <1>a, <2>j, <2>r DEF PrefixStep, ReceiveFinalized, castVote
    <2>8. PrefixState(pre)'
        BY <1>30, <2>s, <2>1, <1>m, <1>a DEF PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
    <2> QED BY <1>30, <2>8, <1>s
<1>31. CASE pre = 30
    <2>s. PClock(7, 6) /\ PViews(6, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, -1)
        BY <1>31, <1>p DEF PrefixState
    <2>1. /\ fVoteTime' = [fVoteTime EXCEPT ![v3][3] = now]
          /\ UNCHANGED <<now, fin, finTime, bestFinalized, bestJustified, voteTime>>
        BY <1>31, <1>a DEF PrefixStep, FaultyVote
    <2>8. PrefixState(pre)'
        <3>1. /\ PClock(7, 6)' /\ PViews(6, 6, 6, 2, 1, 2)' /\ PVotes0(4, 4, 5, 6)'
              /\ PVotes2(4, 6)' /\ PVotes1(4, 5, 5, 7)' /\ PFaulty(4, 7)'
            BY <2>s, <2>1, <1>m, <1>a DEF PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
        <3> QED BY <1>31, <1>a, <3>1 DEF PrefixState
    <2> QED BY <1>31, <2>8, <1>s
<1>33. CASE pre = 32
    <2>s. PClock(7, 7) /\ PViews(6, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, 7)
        BY <1>33, <1>p DEF PrefixState
    <2>1. /\ now' = now + 1
          /\ UNCHANGED <<fin, finTime, bestFinalized, bestJustified, voteTime, fVoteTime>>
        BY <1>33, <1>a DEF PrefixStep, Tick
    <2>2. PClock(8, 7)'
        BY <2>s, <2>1, <1>m DEF PClock
    <2>3. PViews(6, 6, 6, 2, 1, 2)'
        BY <2>s, <2>1, <1>m DEF PViews
    <2>4. PVotes0(4, 4, 5, 6)'
        BY <2>s, <2>1, <1>m DEF PVotes0, PClock
    <2>5. PVotes2(4, 6)'
        BY <2>s, <2>1, <1>m DEF PVotes2, PClock
    <2>6. PVotes1(4, 5, 5, 7)'
        BY <2>s, <2>1, <1>m DEF PVotes1, PClock
    <2>7. PFaulty(4, 7)'
        BY <2>s, <2>1, <1>m DEF PFaulty, PClock
    <2>10. /\ pc' = "rjd" /\ sec' = FALSE /\ rec' = 3 /\ win' = 2 /\ hold' = FALSE /\ hs' = 0 /\ iter' = 0
        BY <1>33, <1>a, <1>p
    <2>11. /\ now' = 8 /\ fin' = 7 /\ \A h \in 0..7 : finTime'[h] = h
           /\ bestFinalized'[v0] = 6 /\ bestFinalized'[v2] = 6 /\ bestFinalized'[v1] = 6
           /\ bestJustified'[v0] = 2 /\ bestJustified'[v2] = 2 /\ bestJustified'[v1] = 1
        BY <2>2, <2>3 DEF PClock, PViews
    <2>12. /\ voteTime'[v0][3] = 5 /\ voteTime'[v0][4] = 6 /\ \A h \in Nat : h > 4 => voteTime'[v0][h] = -1
           /\ voteTime'[v2][3] = -1 /\ voteTime'[v2][4] = 6 /\ \A h \in Nat : h > 4 => voteTime'[v2][h] = -1
           /\ voteTime'[v1][3] = 5 /\ voteTime'[v1][4] = -1 /\ voteTime'[v1][5] = 7
           /\ \A h \in Nat : h > 5 => voteTime'[v1][h] = -1
           /\ fVoteTime'[v3][3] = 7 /\ \A h \in Nat : h > 3 => fVoteTime'[v3][h] = -1
        BY <2>4, <2>5, <2>6, <2>7 DEF PVotes0, PVotes2, PVotes1, PFaulty
    <2>13. \A u \in {v0, v1, v2} : \A h \in Nat : voteTime'[u][h] <= 7
        <3>1. \A h \in Nat : h = 0 \/ h = 1 \/ h = 2 \/ h = 3 \/ h = 4 \/ h = 5 \/ h > 5
            OBVIOUS
        <3>2. \A h \in Nat : voteTime'[v0][h] <= 7
            BY <3>1, <2>4 DEF PVotes0
        <3>3. \A h \in Nat : voteTime'[v2][h] <= 7
            BY <3>1, <2>5 DEF PVotes2
        <3>4. \A h \in Nat : voteTime'[v1][h] <= 7
            BY <3>1, <2>6 DEF PVotes1
        <3> QED BY <3>2, <3>3, <3>4
    <2>14. Dec(3) = v1 /\ Oth(3) = v2 /\ Dec(4) = v2 /\ Oth(4) = v1
        BY DEF Dec, Oth
    <2>15. NextPowerOfTwo[2] = 2 /\ Round(2, 6) = 4 /\ Round(1, 6) = 5
        BY SmallJumps, NextPowerOfTwoDef DEF Round, Jump
    <2>16. Control' /\ Mode' /\ Finality' /\ FinalizedViews' /\ Count' /\ High'
        BY <2>10, <2>11, <2>15 DEF Control, Mode, Gap, Finality, FinalizedViews, Count, High, Last, Two
    <2>17. JustifiedViews' /\ FaultyVotes'
        BY <2>10, <2>11, <2>12, <2>14 DEF JustifiedViews, FaultyVotes, Last, Two
    <2>18. VoteTimes'
        <3>1. \A u \in HonestValidators : \A h \in Heights : voteTime'[u][h] <= now'
            BY <1>t, <2>11, <2>13, ParameterFacts DEF LTypes
        <3>2. voteTime'[v0][3] <= 7 /\ voteTime'[Dec(3)][3] <= 7
            BY <2>12, <2>14
        <3>3. rec' = 3 /\ now' - 1 = 7
            BY <2>10, <2>11
        <3> QED BY <3>1, <3>2, <3>3 DEF VoteTimes
    <2>19. Parity'
        <3> SUFFICES ASSUME NEW h \in Nat, h >= 3
                     PROVE  ~(voteTime'[Oth(h)][h] >= 0)
            BY DEF Parity, Voted
        <3>1. CASE h = 3
            BY <3>1, <2>12, <2>14
        <3>2. CASE h = 4
            BY <3>2, <2>12, <2>14
        <3>3. CASE h > 4
            <4>1. Oth(h) = v2 \/ (Oth(h) = v1 /\ h > 5)
                BY <3>3 DEF Oth
            <4> QED BY <4>1, <3>3, <2>12
        <3> QED BY <3>1, <3>2, <3>3
    <2>20. Paired'
        <3> SUFFICES ASSUME NEW h \in Nat, h >= 3, voteTime'[v0][h] >= 0
                     PROVE  voteTime'[Dec(h)][h] >= 0
            BY DEF Paired, Voted
        <3>1. h = 3 \/ h = 4
            BY <2>12
        <3> QED BY <3>1, <2>12, <2>14
    <2>21. Current'
        BY <2>11, <2>12, <2>15, ParameterFacts DEF Current, Voted
    <2>22. Low'
        <3> SUFFICES ASSUME NEW h \in Nat, 2 < h, h <= 4
                     PROVE  voteTime'[v0][h] >= 0
            BY <2>10, <2>11 DEF Low, Voted
        <3>1. h = 3 \/ h = 4
            OBVIOUS
        <3> QED BY <3>1, <2>12
    <2> QED BY <1>t, <2>10, <2>16, <2>17, <2>18, <2>19, <2>20, <2>21, <2>22 DEF IndInv, LoopInv
<1> QED BY <1>a, <1>tk, <1>fz, <1>8, <1>9, <1>10, <1>11, <1>12, <1>15, <1>16, <1>17, <1>18, <1>21, <1>22, <1>23, <1>24, <1>25, <1>28, <1>29, <1>30, <1>31, <1>33

(**************************************************************************)
(* A step that changes no variable preserves the invariant.               *)
(**************************************************************************)
LEMMA StutterStep ==
ASSUME IndInv, UNCHANGED lvars
PROVE  IndInv'
<1>u. /\ UNCHANGED <<now, fin, finTime, bestFinalized, bestJustified, voteTime, fVoteTime>>
      /\ UNCHANGED <<pc, pre, sec, rec, win, hold, hs, iter>>
    BY DEF lvars, vars
<1>1. LTypes'
    BY <1>u DEF IndInv, LTypes
<1>2. ASSUME pc = "pre"
      PROVE  PrefixInv'
    BY <1>2, <1>u DEF IndInv, PrefixInv, PrefixState, PClock, PViews, PVotes0, PVotes2, PVotes1, PFaulty
<1>3. ASSUME pc /= "pre"
      PROVE  LoopInv'
    BY <1>3, <1>u DEF IndInv, LoopInv, Control, Mode, Count, Gap, Last, Two, Finality, FinalizedViews, JustifiedViews, FaultyVotes, VoteTimes, Dec, Oth, Parity, Paired, Current, Low, High, Voted
<1> QED BY <1>1, <1>2, <1>3, <1>u DEF IndInv

(**************************************************************************)
(* The initial state is the state before the first step of the prefix.    *)
(**************************************************************************)
THEOREM InitIndInv == LInit => IndInv
<1> SUFFICES ASSUME LInit
             PROVE  IndInv
    OBVIOUS
<1> USE DEF Heights
<1>i. /\ now = 0 /\ fin = 0
      /\ finTime = [h \in Nat |-> 0]
      /\ bestFinalized = [v \in {v0, v1, v2} |-> 0]
      /\ bestJustified = [v \in {v0, v1, v2} |-> 0]
      /\ voteTime = [v \in {v0, v1, v2} |-> [h \in Nat |-> IF h = 0 THEN 0 ELSE -1]]
      /\ fVoteTime = [f \in {v3} |-> [h \in Nat |-> IF h = 0 THEN 0 ELSE -1]]
      /\ pc = "pre" /\ pre = 0
      /\ sec = FALSE /\ rec = 3 /\ win = 2 /\ hold = FALSE /\ hs = 0 /\ iter = 0
    BY ParameterFacts DEF LInit, Init
<1>1. LTypes
    BY <1>i, ParameterFacts DEF LTypes
<1>2. PClock(0, 0)
    BY <1>i DEF PClock
<1>3. PViews(0, 0, 0, 0, 0, 0)
    BY <1>i DEF PViews
<1>4. PVotes0(-1, -1, -1, -1) /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1)
    BY <1>i DEF PVotes0, PVotes2, PVotes1
<1>5. PFaulty(-1, -1)
    BY <1>i DEF PFaulty
<1>6. PrefixState(pre)
    BY <1>i, <1>2, <1>3, <1>4, <1>5 DEF PrefixState
<1> QED BY <1>i, <1>1, <1>6 DEF IndInv, PrefixInv

(**************************************************************************)
(* Every step of the strategy, and every stuttering step, preserves       *)
(* IndInv.                                                                *)
(**************************************************************************)
THEOREM IndInvStep == IndInv /\ [LNext]_lvars => IndInv'
<1> SUFFICES ASSUME IndInv, [LNext]_lvars
             PROVE  IndInv'
    OBVIOUS
<1>1. CASE Prefix
    BY <1>1, PrefixStepLemma
<1>2. CASE TakeDec
    BY <1>2, TakeDecStep
<1>3. CASE TakeV0
    BY <1>3, TakeV0Step
<1>4. CASE RecvV2
    BY <1>4, RecvV2Step
<1>5. CASE RecvV1
    BY <1>5, RecvV1Step
<1>6. CASE RecvV0
    BY <1>6, RecvV0Step
<1>7. CASE Complete
    BY <1>7, CompleteStep
<1>8. CASE FinalizeNext
    BY <1>8, FinalizeNextStep
<1>9. CASE SecondUnit
    BY <1>9, SecondUnitStep
<1>10. CASE NextIteration
    BY <1>10, NextIterationStep
<1>11. CASE UNCHANGED lvars
    BY <1>11, StutterStep
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF LNext, Iteration

(**************************************************************************)
(* IndInv holds in every state of every behavior of the strategy.         *)
(**************************************************************************)
THEOREM IndInvTheorem == LadderSpec => []IndInv
BY InitIndInv, IndInvStep, PTL DEF LadderSpec

(**************************************************************************)
(* Every step of the strategy is a step of the model: each action of the  *)
(* strategy is an action of Next for an honest validator and a height, or *)
(* for the faulty validator, or a step of the environment.                *)
(**************************************************************************)
LEMMA StepRefines ==
ASSUME IndInv, [LNext]_lvars
PROVE  [Next]_vars
<1> USE DEF Heights
<1>v. /\ v0 \in HonestValidators /\ v2 \in HonestValidators /\ v1 \in HonestValidators
      /\ v3 \in FaultyValidators
    BY ParameterFacts
<1>n. now \in Nat /\ rec \in Nat /\ bestFinalized \in [HonestValidators -> Nat]
    BY DEF IndInv, LTypes
<1>h. /\ \A v \in HonestValidators : \A h \in Nat : ReceiveFinalized(v, h) => Next
      /\ \A v \in HonestValidators : \A h \in Nat : ReceiveJustified(v, h) => Next
      /\ \A h \in Nat : FaultyVote(v3, h) => Next
      /\ Tick => Next
      /\ Finalize => Next
    BY <1>v DEF Next, EnvNext, HonestNext, FaultyNext
<1>1. CASE Prefix
    <2>1. PrefixStep(pre)
        BY <1>1 DEF Prefix
    <2> QED BY <2>1, <1>h, <1>v DEF PrefixStep
<1>2. CASE TakeDec
    BY <1>2, <1>h, <1>n, DecFacts DEF TakeDec
<1>3. CASE TakeV0
    BY <1>3, <1>h, <1>n, <1>v DEF TakeV0
<1>4. CASE RecvV2 \/ RecvV1 \/ RecvV0
    <2>1. PICK v \in HonestValidators : ReceiveFinalized(v, now - 1)
        BY <1>4, <1>v DEF RecvV2, RecvV1, RecvV0
    <2>2. now - 1 \in Nat
        BY <2>1, <1>n DEF ReceiveFinalized
    <2> QED BY <2>1, <2>2, <1>h
<1>5. CASE Complete
    BY <1>5, <1>h, <1>n DEF Complete
<1>6. CASE FinalizeNext
    BY <1>6, <1>h DEF FinalizeNext
<1>7. CASE SecondUnit \/ NextIteration
    BY <1>7, <1>h DEF SecondUnit, NextIteration
<1>8. CASE UNCHANGED lvars
    BY <1>8 DEF lvars
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF LNext, Iteration

(**************************************************************************)
(* Every behavior of the strategy is a behavior of the real-time model    *)
(* with faulty votes.                                                     *)
(**************************************************************************)
THEOREM LadderRefinesSpec == LadderSpec => Spec
<1>1. IndInv /\ [LNext]_lvars => [Next]_vars
    BY StepRefines
<1> QED BY <1>1, IndInvTheorem, PTL DEF LadderSpec, Spec, LInit

(**************************************************************************)
(* The number of justification proofs that $v3$ has completed after the   *)
(* prefix: one per completed iteration, and one more once it has voted in *)
(* the current iteration.                                                 *)
(**************************************************************************)
Completed == iter + (IF pc \in {"fin", "tick"} /\ Last THEN 1 ELSE 0)

(**************************************************************************)
(* The lag exceeds half the number of completed proofs, for $v0$ and one  *)
(* of $v1$ and $v2$: the finalized height of $v0$ lies more than the gap  *)
(* above the justified height of the validator that does not hold $rec$,  *)
(* and the number of iterations is less than twice the gap (Count and     *)
(* Mode).                                                                 *)
(**************************************************************************)
LEMMA LagFromInv ==
ASSUME IndInv, NEW a \in Nat, Completed > 2 * a
PROVE  /\ \E w \in {v1, v2} : bestFinalized[v0] - bestJustified[w] > a
       /\ ~LagBound(a)
<1> USE DEF Heights
<1>ty. LTypes
    BY DEF IndInv
<1>n. /\ now \in Nat /\ rec \in Nat /\ win \in Nat /\ hs \in Nat /\ iter \in Nat
      /\ sec \in BOOLEAN /\ hold \in BOOLEAN
    BY <1>ty DEF LTypes
<1>1. pc /= "pre"
    BY <1>n DEF IndInv, PrefixInv, Completed
<1>l. Mode /\ FinalizedViews /\ JustifiedViews /\ Count
    BY <1>1 DEF IndInv, LoopInv
<1> DEFINE G == now - 2 - rec - (IF sec THEN 1 ELSE 0)
<1>2. G \in Int /\ iter < 2 * G
    <2>1. hold = FALSE => win < G /\ iter <= G + win
        BY <1>l, <1>n DEF Mode, Count, Gap
    <2>2. hold = TRUE => G = 2 * win /\ rec - hs <= win - 1 /\ iter <= 3 * win + (rec - hs) - 1
        BY <1>l, <1>n DEF Mode, Count, Gap
    <2> QED BY <2>1, <2>2, <1>n
<1>c. 2 * a < iter + 1
    BY <1>n DEF Completed
<1>3. /\ v0 \in HonestValidators /\ Oth(rec) \in HonestValidators
      /\ bestFinalized[v0] >= now - 2 /\ bestJustified[Oth(rec)] = rec - 1
    BY <1>l, <1>n, DecFacts, ParameterFacts DEF FinalizedViews, JustifiedViews
<1>4. /\ bestFinalized[v0] \in Int /\ bestJustified[Oth(rec)] \in Int
      /\ ~(bestFinalized[v0] - bestJustified[Oth(rec)] <= a)
    <2>1. bestFinalized[v0] \in Nat
        BY <1>3, <1>ty DEF LTypes
    <2> QED BY <2>1, <1>2, <1>3, <1>c, <1>n
<1> HIDE DEF G
<1>5. \E u1, u2 \in HonestValidators : ~(bestFinalized[u1] - bestJustified[u2] <= a)
    BY <1>3, <1>4
<1>6. \E w \in {v1, v2} : bestFinalized[v0] - bestJustified[w] > a
    <2>1. Oth(rec) \in {v1, v2}
        BY DEF Oth
    <2> QED BY <2>1, <1>4
<1> QED BY <1>5, <1>6 DEF LagBound

(**************************************************************************)
(* Under the strategy, the lag exceeds $a$ once $v3$ has completed more   *)
(* than $2 a$ proofs after the prefix.                                    *)
(**************************************************************************)
THEOREM LagTheorem == LadderSpec => [](\A a \in Nat : Completed > 2 * a => ~LagBound(a))
<1>1. IndInv => \A a \in Nat : Completed > 2 * a => ~LagBound(a)
    BY LagFromInv
<1> QED BY <1>1, IndInvTheorem, PTL

(**************************************************************************)
(* The strategy is never stuck                                            *)
(**************************************************************************)

(**************************************************************************)
(* While the justification of $rec$ is handed out, its justification      *)
(* proof has been complete for one time unit: $v0$, the validator of the  *)
(* parity of $rec$, and $v3$ voted for $rec$ before the current time.     *)
(**************************************************************************)
LEMMA RecComplete ==
ASSUME IndInv, pc \in {"rjd", "rj0"}
PROVE  VotesSentBy(rec, now - delta)
<1> USE DEF Heights
<1>ty. LTypes
    BY DEF IndInv
<1>l. Control /\ Mode /\ JustifiedViews /\ FaultyVotes /\ VoteTimes /\ Paired /\ Low
    BY DEF IndInv, LoopInv
<1>n. /\ rec \in Nat /\ now \in Nat /\ win \in Nat /\ rec >= 3 /\ win >= 2
      /\ sec = FALSE /\ now - 2 - rec >= 3
    <2>1. rec \in Nat /\ now \in Nat /\ win \in Nat /\ sec \in BOOLEAN /\ hold \in BOOLEAN
        BY <1>ty DEF LTypes
    <2>2. sec = FALSE /\ rec >= 3 /\ win >= 2
        BY <1>l, <2>1 DEF Control, Mode
    <2> QED BY <2>1, <2>2, <1>l DEF Mode, Gap
<1> DEFINE S == VotersBy(rec, now - 1)
           d == Dec(rec)
<1>1. S \in SUBSET {v0, v1, v2, v3}
    BY ParameterFacts DEF VotersBy
<1>2. voteTime[v0][rec] >= 0 /\ voteTime[v0][rec] <= now - 1
    <2>1. bestJustified[v0] = rec - 1
        BY <1>l DEF JustifiedViews
    <2>2. voteTime[v0][rec] >= 0
        BY <2>1, <1>l, <1>n DEF Low, Voted
    <2> QED BY <2>2, <1>l DEF VoteTimes
<1>3. d \in {v1, v2} /\ voteTime[d][rec] >= 0 /\ voteTime[d][rec] <= now - 1
    <2>1. d \in {v1, v2}
        BY <1>n, DecFacts
    <2>2. voteTime[d][rec] >= 0
        BY <1>2, <1>l, <1>n DEF Paired, Voted
    <2> QED BY <2>1, <2>2, <1>l DEF VoteTimes
<1>4. fVoteTime[v3][rec] >= 0 /\ fVoteTime[v3][rec] <= now - 1
    BY <1>l, <1>n DEF FaultyVotes
<1>5. v0 \in S /\ d \in S /\ v3 \in S
    BY <1>2, <1>3, <1>4, ParameterFacts DEF VotersBy
<1>6. S \in Quorums
    <2> HIDE DEF S, d
    <2> QED BY <1>1, <1>3, <1>5, QuorumOfThree
<1> QED BY <1>6, ParameterFacts DEF VotesSentBy

(**************************************************************************)
(* A height for which neither $v3$ nor both $v2$ and $v1$ voted by time   *)
(* $t$ has no justification proof that is complete by time $t$.           *)
(**************************************************************************)
LEMMA NotSentBy ==
ASSUME NEW h, NEW t,
       ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= t),
       ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= t) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= t)
PROVE  ~VotesSentBy(h, t)
<1> DEFINE S == VotersBy(h, t)
<1>1. v3 \notin S /\ ~(v2 \in S /\ v1 \in S)
    BY ParameterFacts DEF VotersBy
<1>2. S \notin Quorums
    <2> HIDE DEF S
    <2> QED BY <1>1, QuorumNeeds
<1> QED BY <1>2 DEF VotesSentBy

(**************************************************************************)
(* When the strategy lets time advance, the guard of Tick holds: every    *)
(* honest validator has received the height finalized one time unit ago,  *)
(* and no height above the justified height of an honest validator has a  *)
(* justification proof that was complete Delta ago. Such a height is at   *)
(* least $rec$; the faulty validator voted for $rec$ at most two time     *)
(* units ago, for $rec + 1$ not before the current time, and for no       *)
(* height above; and one of $v1$ and $v2$ has not voted for the height.   *)
(**************************************************************************)
LEMMA TickGuard ==
ASSUME IndInv, pc = "tick"
PROVE  /\ \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
       /\ \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
<1> USE DEF Heights
<1>ty. LTypes
    BY DEF IndInv
<1>l. Control /\ Finality /\ FinalizedViews /\ JustifiedViews /\ FaultyVotes /\ Parity
    BY DEF IndInv, LoopInv
<1>n. rec \in Nat /\ now \in Nat /\ fin \in Nat /\ rec >= 3 /\ sec \in BOOLEAN
    BY <1>ty, <1>l DEF LTypes, Control
<1>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
    <2>1. \A v \in HonestValidators : bestFinalized[v] = now - 1
        BY <1>l, ParameterFacts DEF FinalizedViews
    <2>2. \A h \in 0..fin : finTime[h] = h
        BY <1>l DEF Finality
    <2> QED BY <2>1, <2>2, <1>n, ParameterFacts
<1>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
    <2> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                 PROVE  ~VotesSentBy(h, now - Delta)
        OBVIOUS
    <2>1. h >= rec
        <3>1. bestJustified[v0] = rec /\ bestJustified[Dec(rec)] = rec /\ bestJustified[Oth(rec)] = rec - 1
            BY <1>l DEF JustifiedViews
        <3>2. v = v0 \/ v = Dec(rec) \/ v = Oth(rec)
            BY <1>n, ParameterFacts DEF Dec, Oth
        <3> QED BY <3>1, <3>2, <1>n
    <2>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= now - Delta)
        <3>0. fVoteTime[v3][h] \in Int /\ fVoteTime[v3][rec + 1] \in Int /\ Delta = 3
            BY <1>ty, <1>n, ParameterFacts DEF LTypes
        <3>1. CASE h = rec
            BY <3>0, <3>1, <1>l, <1>n DEF FaultyVotes
        <3>2. CASE h = rec + 1
            <4>1. fVoteTime[v3][rec + 1] = now \/ fVoteTime[v3][rec + 1] < 0
                BY <1>l DEF FaultyVotes
            <4> QED BY <4>1, <3>2, <1>n, <3>0
        <3>3. CASE h > rec + 1
            BY <3>3, <1>l, <3>0 DEF FaultyVotes
        <3> QED BY <3>1, <3>2, <3>3, <2>1, <1>n
    <2>3. \/ ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= now - Delta)
          \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= now - Delta)
        <3>1. Oth(h) \in {v1, v2} /\ ~(voteTime[Oth(h)][h] >= 0)
            BY <2>1, <1>l, <1>n, DecFacts DEF Parity, Voted
        <3> QED BY <3>1
    <2> QED BY <2>2, <2>3, NotSentBy
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* Each action of an iteration is enabled when the strategy is at it: its *)
(* enabling condition follows from the invariant, and the step changes    *)
(* $pc$ or the clock.                                                     *)
(**************************************************************************)
LEMMA EnabledTakeDec ==
ASSUME IndInv, pc = "rjd"
PROVE  ENABLED <<TakeDec>>_lvars
<1>ty. LTypes
    BY DEF IndInv
<1>l. Control /\ Mode /\ FinalizedViews /\ JustifiedViews
    BY DEF IndInv, LoopInv
<1>n. rec \in Nat /\ now \in Nat /\ win \in Nat /\ sec \in BOOLEAN /\ hold \in BOOLEAN
    BY <1>ty DEF LTypes
<1>1. bestJustified[Dec(rec)] < rec /\ rec < bestFinalized[Dec(rec)]
    <2>1. sec = FALSE /\ now - 2 - rec >= 3
        BY <1>l, <1>n DEF Control, Mode, Gap
    <2>2. bestJustified[Dec(rec)] = rec - 2 /\ bestFinalized[Dec(rec)] = now - 2
        BY <1>l, <1>n, DecFacts DEF JustifiedViews, FinalizedViews
    <2> QED BY <2>1, <2>2, <1>n
<1>2. VotesSentBy(rec, now - delta)
    BY RecComplete
<1>3. CASE voteTime[Dec(rec)][Round(rec, bestFinalized[Dec(rec)])] < 0
    BY <1>1, <1>2, <1>3, ExpandENABLED DEF TakeDec, ReceiveJustified, castVote, lvars, vars, Dec
<1>4. CASE ~(voteTime[Dec(rec)][Round(rec, bestFinalized[Dec(rec)])] < 0)
    BY <1>1, <1>2, <1>4, ExpandENABLED DEF TakeDec, ReceiveJustified, castVote, lvars, vars, Dec
<1> QED BY <1>3, <1>4

LEMMA EnabledTakeV0 ==
ASSUME IndInv, pc = "rj0"
PROVE  ENABLED <<TakeV0>>_lvars
<1>ty. LTypes
    BY DEF IndInv
<1>l. Control /\ Mode /\ FinalizedViews /\ JustifiedViews
    BY DEF IndInv, LoopInv
<1>n. rec \in Nat /\ now \in Nat /\ win \in Nat /\ sec \in BOOLEAN /\ hold \in BOOLEAN
    BY <1>ty DEF LTypes
<1>1. bestJustified[v0] < rec /\ rec <= bestFinalized[v0]
    <2>1. sec = FALSE /\ now - 2 - rec >= 3
        BY <1>l, <1>n DEF Control, Mode, Gap
    <2>2. bestJustified[v0] = rec - 1 /\ bestFinalized[v0] = now - 2
        BY <1>l DEF JustifiedViews, FinalizedViews
    <2> QED BY <2>1, <2>2, <1>n
<1>2. VotesSentBy(rec, now - delta)
    BY RecComplete
<1>3. CASE voteTime[v0][Round(rec, bestFinalized[v0])] < 0
    BY <1>1, <1>2, <1>3, ExpandENABLED DEF TakeV0, ReceiveJustified, castVote, lvars, vars
<1>4. CASE ~(voteTime[v0][Round(rec, bestFinalized[v0])] < 0)
    BY <1>1, <1>2, <1>4, ExpandENABLED DEF TakeV0, ReceiveJustified, castVote, lvars, vars
<1> QED BY <1>3, <1>4

(**************************************************************************)
(* The height finalized one time unit ago is receivable, and a validator  *)
(* that has not taken its receive step of this time unit is below it.     *)
(**************************************************************************)
LEMMA ReceivableNow ==
ASSUME IndInv, pc \in {"rf2", "rf1", "rf0"}
PROVE  /\ now - 1 <= fin /\ finTime[now - 1] + delta <= now
       /\ pc = "rf2" => bestFinalized[v2] < now - 1
       /\ pc = "rf1" => bestFinalized[v1] < now - 1
       /\ pc = "rf0" => bestFinalized[v0] < now - 1
<1>ty. LTypes
    BY DEF IndInv
<1>l. Finality /\ FinalizedViews
    BY DEF IndInv, LoopInv
<1>n. now \in Nat /\ fin \in Nat
    BY <1>ty DEF LTypes
<1>1. fin = now - 1 /\ finTime[now - 1] = now - 1
    BY <1>l, <1>n DEF Finality
<1> QED BY <1>1, <1>l, <1>n, ParameterFacts DEF FinalizedViews

LEMMA EnabledRecvV2 ==
ASSUME IndInv, pc = "rf2"
PROVE  ENABLED <<RecvV2>>_lvars
BY ReceivableNow, ExpandENABLED DEF RecvV2, ReceiveFinalized, castVote, lvars, vars

LEMMA EnabledRecvV1 ==
ASSUME IndInv, pc = "rf1"
PROVE  ENABLED <<RecvV1>>_lvars
<1>1. bestFinalized[v1] < now - 1 /\ now - 1 <= fin /\ finTime[now - 1] + delta <= now
    BY ReceivableNow
<1>2. CASE bestJustified[v1] < now - 1 /\ voteTime[v1][Round(bestJustified[v1], now - 1)] < 0
    BY <1>1, <1>2, ExpandENABLED DEF RecvV1, ReceiveFinalized, castVote, lvars, vars
<1>3. CASE bestJustified[v1] < now - 1 /\ ~(voteTime[v1][Round(bestJustified[v1], now - 1)] < 0)
    BY <1>1, <1>3, ExpandENABLED DEF RecvV1, ReceiveFinalized, castVote, lvars, vars
<1>4. CASE ~(bestJustified[v1] < now - 1)
    BY <1>1, <1>4, ExpandENABLED DEF RecvV1, ReceiveFinalized, castVote, lvars, vars
<1> QED BY <1>2, <1>3, <1>4

LEMMA EnabledRecvV0 ==
ASSUME IndInv, pc = "rf0"
PROVE  ENABLED <<RecvV0>>_lvars
<1>1. bestFinalized[v0] < now - 1 /\ now - 1 <= fin /\ finTime[now - 1] + delta <= now
    BY ReceivableNow
<1>2. CASE bestJustified[v0] < now - 1 /\ voteTime[v0][Round(bestJustified[v0], now - 1)] < 0
    BY <1>1, <1>2, ExpandENABLED DEF RecvV0, ReceiveFinalized, castVote, lvars, vars
<1>3. CASE bestJustified[v0] < now - 1 /\ ~(voteTime[v0][Round(bestJustified[v0], now - 1)] < 0)
    BY <1>1, <1>3, ExpandENABLED DEF RecvV0, ReceiveFinalized, castVote, lvars, vars
<1>4. CASE ~(bestJustified[v0] < now - 1)
    BY <1>1, <1>4, ExpandENABLED DEF RecvV0, ReceiveFinalized, castVote, lvars, vars
<1> QED BY <1>2, <1>3, <1>4

LEMMA EnabledComplete ==
ASSUME IndInv, pc = "fv"
PROVE  ENABLED <<Complete>>_lvars
<1>ty. LTypes
    BY DEF IndInv
<1>l. Control /\ Mode /\ Finality /\ FaultyVotes
    BY DEF IndInv, LoopInv
<1>n. rec \in Nat /\ now \in Nat /\ win \in Nat /\ fin \in Nat /\ sec \in BOOLEAN /\ hold \in BOOLEAN
    BY <1>ty DEF LTypes
<1>1. rec + 1 <= fin /\ finTime[rec + 1] + delta <= now /\ fVoteTime[v3][rec + 1] < 0
    <2>1. now - 2 - rec - (IF sec THEN 1 ELSE 0) >= 3
        BY <1>l, <1>n DEF Mode, Gap
    <2>2. fin = now - 1 /\ finTime[rec + 1] = rec + 1
        BY <2>1, <1>l, <1>n DEF Finality
    <2> QED BY <2>1, <2>2, <1>l, <1>n, ParameterFacts DEF FaultyVotes
<1> QED BY <1>1, ExpandENABLED DEF Complete, FaultyVote, lvars, vars

LEMMA EnabledFinalizeNext ==
ASSUME IndInv, pc = "fin"
PROVE  ENABLED <<FinalizeNext>>_lvars
<1>ty. LTypes
    BY DEF IndInv
<1>l. Finality
    BY DEF IndInv, LoopInv
<1>n. now \in Nat /\ fin \in Nat
    BY <1>ty DEF LTypes
<1>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
    <2>1. fin = now - 1 /\ finTime[fin] = fin
        BY <1>l, <1>n DEF Finality
    <2> QED BY <2>1, <1>n, ParameterFacts DEF Heights
<1> QED BY <1>1, ExpandENABLED DEF FinalizeNext, Finalize, lvars, vars

LEMMA EnabledSecondUnit ==
ASSUME IndInv, pc = "tick", ~Last
PROVE  ENABLED <<SecondUnit>>_lvars
BY TickGuard, ExpandENABLED DEF SecondUnit, Tick, lvars, vars

LEMMA EnabledNextIteration ==
ASSUME IndInv, pc = "tick", Last
PROVE  ENABLED <<NextIteration>>_lvars
BY TickGuard, ExpandENABLED DEF NextIteration, Tick, lvars, vars

(**************************************************************************)
(* A set of validators that contains the three honest ones is a quorum.   *)
(**************************************************************************)
LEMMA QuorumOfHonest ==
ASSUME NEW S \in SUBSET {v0, v1, v2, v3}, v0 \in S, v2 \in S, v1 \in S
PROVE  S \in Quorums
<1>1. CASE v3 \in S
    <2>1. S = {v0, v1, v2, v3}
        BY <1>1
    <2> QED BY <2>1, ParameterFacts
<1>2. CASE v3 \notin S
    <2>1. S = {v0, v1, v2}
        BY <1>2
    <2> QED BY <2>1, ParameterFacts
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* Every step of the prefix is enabled when the strategy is at it. One    *)
(* case for each step: the enabling condition of its action holds in the  *)
(* state after the steps before it. A justification that is received has  *)
(* the votes of three validators, and when time advances, no height above *)
(* the justified height of an honest validator has the votes of a quorum  *)
(* that were cast Delta ago.                                              *)
(**************************************************************************)
LEMMA EnabledPrefix ==
ASSUME IndInv, pc = "pre"
PROVE  ENABLED <<Prefix>>_lvars
<1> USE DEF Heights
<1>ty. LTypes
    BY DEF IndInv
<1>p. pre \in 0..32 /\ PrefixState(pre)
    BY DEF IndInv, PrefixInv
<1>m. /\ HonestValidators = {v0, v1, v2} /\ FaultyValidators = {v3}
      /\ v0 /= v2 /\ v0 /= v1 /\ v2 /= v1 /\ v3 /= v0 /\ v3 /= v2 /\ v3 /= v1
      /\ delta = 1 /\ Delta = 3 /\ FinPeriod = 1
      /\ voteTime \in [{v0, v1, v2} -> [Nat -> Int]]
      /\ fVoteTime \in [{v3} -> [Nat -> Int]]
    BY <1>ty, ParameterFacts DEF LTypes
<1>1. CASE pre = 0
    <2>s. PClock(0, 0) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>1, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 0 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 0 /\ now - Delta = -3
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= -3)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= -3) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= -3)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>1, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>2. CASE pre = 1
    <2>s. PClock(1, 0) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>2, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 1 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>2, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>3. CASE pre = 2
    <2>s. PClock(1, 1) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>3, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 2 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 0 /\ now - Delta = -2
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= -2)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= -2) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= -2)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>3, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>4. CASE pre = 3
    <2>s. PClock(2, 1) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>4, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 3 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>4, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>5. CASE pre = 4
    <2>s. PClock(2, 2) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>5, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 4 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 0 /\ now - Delta = -1
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= -1)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= -1) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= -1)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>5, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>6. CASE pre = 5
    <2>s. PClock(3, 2) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>6, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 5 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>6, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>7. CASE pre = 6
    <2>s. PClock(3, 3) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>7, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 6 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 0 /\ now - Delta = 0
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= 0)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= 0) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= 0)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>7, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>8. CASE pre = 7
    <2>s. PClock(4, 3) /\ PViews(0, 0, 0, 0, 0, 0) /\ PVotes0(-1, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>8, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 7 /\ ReceiveFinalized(v0, 2)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v0] < 2 /\ bestJustified[v0] < 2 /\ 2 <= fin /\ finTime[2] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>8, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>9. CASE pre = 8
    <2>s. PClock(4, 3) /\ PViews(2, 0, 0, 0, 0, 0) /\ PVotes0(4, -1, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>9, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 8 /\ ReceiveFinalized(v0, 3)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v0] < 3 /\ bestJustified[v0] < 3 /\ 3 <= fin /\ finTime[3] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>9, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>10. CASE pre = 9
    <2>s. PClock(4, 3) /\ PViews(3, 0, 0, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(-1, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>10, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 9 /\ ReceiveFinalized(v2, 3)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v2] < 3 /\ bestJustified[v2] < 3 /\ 3 <= fin /\ finTime[3] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>10, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>11. CASE pre = 10
    <2>s. PClock(4, 3) /\ PViews(3, 0, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(-1, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>11, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 10 /\ ReceiveFinalized(v1, 2)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v1] < 2 /\ bestJustified[v1] < 2 /\ 2 <= fin /\ finTime[2] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>11, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>12. CASE pre = 11
    <2>s. PClock(4, 3) /\ PViews(3, 2, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, -1, -1, -1) /\ PFaulty(-1, -1)
        BY <1>12, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 11 /\ FaultyVote(v3, 1)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. 1 <= fin /\ finTime[1] + delta <= now /\ fVoteTime[v3][1] < 0
        BY <2>s, <1>m DEF PClock, PFaulty
    <2>3. ENABLED <<B>>_lvars
        BY <1>12, <2>1, ExpandENABLED DEF FaultyVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>13. CASE pre = 12
    <2>s. PClock(4, 3) /\ PViews(3, 2, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, -1, -1, -1) /\ PFaulty(4, -1)
        BY <1>13, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 12 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>13, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>14. CASE pre = 13
    <2>s. PClock(4, 4) /\ PViews(3, 2, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, -1, -1, -1) /\ PFaulty(4, -1)
        BY <1>14, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 13 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 0 /\ now - Delta = 1
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= 1)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= 1) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= 1)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>14, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>15. CASE pre = 14
    <2>s. PClock(5, 4) /\ PViews(3, 2, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, -1, -1, -1) /\ PFaulty(4, -1)
        BY <1>15, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 14 /\ ReceiveFinalized(v1, 4)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v1] < 4 /\ bestJustified[v1] < 4 /\ 4 <= fin /\ finTime[4] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>15, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>16. CASE pre = 15
    <2>s. PClock(5, 4) /\ PViews(3, 4, 3, 0, 0, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, -1, -1) /\ PFaulty(4, -1)
        BY <1>16, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 15 /\ ReceiveJustified(v1, 1)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestJustified[v1] < 1 /\ 1 <= bestFinalized[v1] /\ 1 < bestFinalized[v1]
        BY <2>s DEF PViews
    <2>2. VotesSentBy(1, now - delta)
        <3> DEFINE S == VotersBy(1, 4)
        <3>1. now - delta = 4
            BY <2>s, <1>m DEF PClock
        <3>2. S \in SUBSET {v0, v1, v2, v3}
            BY <1>m DEF VotersBy
        <3>3. v0 \in S /\ v1 \in S /\ v3 \in S
            BY <2>s, <1>m DEF VotersBy, PVotes0, PVotes2, PVotes1, PFaulty
        <3>4. S \in Quorums
            <4> HIDE DEF S
            <4> QED BY <3>2, <3>3, QuorumOfThree
        <3> QED BY <3>1, <3>4 DEF VotesSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>16, <2>1, <2>2, ExpandENABLED DEF ReceiveJustified, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>17. CASE pre = 16
    <2>s. PClock(5, 4) /\ PViews(3, 4, 3, 0, 1, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>17, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 16 /\ ReceiveJustified(v0, 1)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestJustified[v0] < 1 /\ 1 <= bestFinalized[v0] /\ 1 < bestFinalized[v0]
        BY <2>s DEF PViews
    <2>2. VotesSentBy(1, now - delta)
        <3> DEFINE S == VotersBy(1, 4)
        <3>1. now - delta = 4
            BY <2>s, <1>m DEF PClock
        <3>2. S \in SUBSET {v0, v1, v2, v3}
            BY <1>m DEF VotersBy
        <3>3. v0 \in S /\ v1 \in S /\ v3 \in S
            BY <2>s, <1>m DEF VotersBy, PVotes0, PVotes2, PVotes1, PFaulty
        <3>4. S \in Quorums
            <4> HIDE DEF S
            <4> QED BY <3>2, <3>3, QuorumOfThree
        <3> QED BY <3>1, <3>4 DEF VotesSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>17, <2>1, <2>2, ExpandENABLED DEF ReceiveJustified, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>18. CASE pre = 17
    <2>s. PClock(5, 4) /\ PViews(3, 4, 3, 1, 1, 0) /\ PVotes0(4, 4, -1, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>18, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 17 /\ ReceiveFinalized(v0, 4)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v0] < 4 /\ bestJustified[v0] < 4 /\ 4 <= fin /\ finTime[4] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>18, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>19. CASE pre = 18
    <2>s. PClock(5, 4) /\ PViews(4, 4, 3, 1, 1, 0) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>19, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 18 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>19, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>20. CASE pre = 19
    <2>s. PClock(5, 5) /\ PViews(4, 4, 3, 1, 1, 0) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>20, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 19 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 0 /\ now - Delta = 2
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= 2)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= 2) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= 2)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>20, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>21. CASE pre = 20
    <2>s. PClock(6, 5) /\ PViews(4, 4, 3, 1, 1, 0) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, -1) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>21, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 20 /\ ReceiveFinalized(v2, 5)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v2] < 5 /\ bestJustified[v2] < 5 /\ 5 <= fin /\ finTime[5] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>21, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>22. CASE pre = 21
    <2>s. PClock(6, 5) /\ PViews(4, 4, 5, 1, 1, 0) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>22, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 21 /\ ReceiveJustified(v2, 2)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestJustified[v2] < 2 /\ 2 <= bestFinalized[v2] /\ 2 < bestFinalized[v2]
        BY <2>s DEF PViews
    <2>2. VotesSentBy(2, now - delta)
        <3> DEFINE S == VotersBy(2, 5)
        <3>1. now - delta = 5
            BY <2>s, <1>m DEF PClock
        <3>2. S \in SUBSET {v0, v1, v2, v3}
            BY <1>m DEF VotersBy
        <3>3. v0 \in S /\ v2 \in S /\ v1 \in S
            BY <2>s, <1>m DEF VotersBy, PVotes0, PVotes2, PVotes1, PFaulty
        <3>4. S \in Quorums
            <4> HIDE DEF S
            <4> QED BY <3>2, <3>3, QuorumOfHonest
        <3> QED BY <3>1, <3>4 DEF VotesSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>22, <2>1, <2>2, ExpandENABLED DEF ReceiveJustified, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>23. CASE pre = 22
    <2>s. PClock(6, 5) /\ PViews(4, 4, 5, 1, 1, 2) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>23, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 22 /\ ReceiveJustified(v0, 2)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestJustified[v0] < 2 /\ 2 <= bestFinalized[v0] /\ 2 < bestFinalized[v0]
        BY <2>s DEF PViews
    <2>2. VotesSentBy(2, now - delta)
        <3> DEFINE S == VotersBy(2, 5)
        <3>1. now - delta = 5
            BY <2>s, <1>m DEF PClock
        <3>2. S \in SUBSET {v0, v1, v2, v3}
            BY <1>m DEF VotersBy
        <3>3. v0 \in S /\ v2 \in S /\ v1 \in S
            BY <2>s, <1>m DEF VotersBy, PVotes0, PVotes2, PVotes1, PFaulty
        <3>4. S \in Quorums
            <4> HIDE DEF S
            <4> QED BY <3>2, <3>3, QuorumOfHonest
        <3> QED BY <3>1, <3>4 DEF VotesSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>23, <2>1, <2>2, ExpandENABLED DEF ReceiveJustified, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>24. CASE pre = 23
    <2>s. PClock(6, 5) /\ PViews(4, 4, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, -1)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>24, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 23 /\ ReceiveFinalized(v0, 5)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v0] < 5 /\ bestJustified[v0] < 5 /\ 5 <= fin /\ finTime[5] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>24, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>25. CASE pre = 24
    <2>s. PClock(6, 5) /\ PViews(5, 4, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>25, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 24 /\ ReceiveFinalized(v1, 5)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v1] < 5 /\ bestJustified[v1] < 5 /\ 5 <= fin /\ finTime[5] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>25, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>26. CASE pre = 25
    <2>s. PClock(6, 5) /\ PViews(5, 5, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>26, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 25 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>26, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>27. CASE pre = 26
    <2>s. PClock(6, 6) /\ PViews(5, 5, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>27, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 26 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 1 /\ now - Delta = 3
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= 3)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= 3) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= 3)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>27, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>28. CASE pre = 27
    <2>s. PClock(7, 6) /\ PViews(5, 5, 5, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>28, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 27 /\ ReceiveFinalized(v2, 6)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v2] < 6 /\ bestJustified[v2] < 6 /\ 6 <= fin /\ finTime[6] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>28, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>29. CASE pre = 28
    <2>s. PClock(7, 6) /\ PViews(5, 5, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, -1) /\ PFaulty(4, -1)
        BY <1>29, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 28 /\ ReceiveFinalized(v1, 6)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v1] < 6 /\ bestJustified[v1] < 6 /\ 6 <= fin /\ finTime[6] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>29, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>30. CASE pre = 29
    <2>s. PClock(7, 6) /\ PViews(5, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, -1)
        BY <1>30, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 29 /\ ReceiveFinalized(v0, 6)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. bestFinalized[v0] < 6 /\ bestJustified[v0] < 6 /\ 6 <= fin /\ finTime[6] + delta <= now
        BY <2>s, <1>m DEF PClock, PViews
    <2>3. ENABLED <<B>>_lvars
        BY <1>30, <2>1, ExpandENABLED DEF ReceiveFinalized, castVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>31. CASE pre = 30
    <2>s. PClock(7, 6) /\ PViews(6, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, -1)
        BY <1>31, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 30 /\ FaultyVote(v3, 3)
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. 3 <= fin /\ finTime[3] + delta <= now /\ fVoteTime[v3][3] < 0
        BY <2>s, <1>m DEF PClock, PFaulty
    <2>3. ENABLED <<B>>_lvars
        BY <1>31, <2>1, ExpandENABLED DEF FaultyVote, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>32. CASE pre = 31
    <2>s. PClock(7, 6) /\ PViews(6, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, 7)
        BY <1>32, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 31 /\ Finalize
                    /\ pre' = pre + 1 /\ pc' = "pre" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. fin + 1 \in Heights /\ finTime[fin] + FinPeriod <= now
        BY <2>s, <1>m DEF PClock
    <2>3. ENABLED <<B>>_lvars
        BY <1>32, <2>1, ExpandENABLED DEF Finalize, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1>33. CASE pre = 32
    <2>s. PClock(7, 7) /\ PViews(6, 6, 6, 2, 1, 2) /\ PVotes0(4, 4, 5, 6)
          /\ PVotes2(4, 6) /\ PVotes1(4, 5, 5, 7) /\ PFaulty(4, 7)
        BY <1>33, <1>p DEF PrefixState
    <2> DEFINE B == /\ pc = "pre" /\ pre = 32 /\ Tick
                    /\ pre' = pre + 1 /\ pc' = "rjd" /\ UNCHANGED <<sec, rec, win, hold, hs, iter>>
    <2>1. \A v \in HonestValidators : \A h \in 0..fin : finTime[h] + Delta <= now => h <= bestFinalized[v]
        BY <2>s, <1>m DEF PClock, PViews
    <2>2. \A v \in HonestValidators : \A h \in Heights : VotesSentBy(h, now - Delta) => h <= bestJustified[v]
        <3> SUFFICES ASSUME NEW v \in HonestValidators, NEW h \in Heights, ~(h <= bestJustified[v])
                     PROVE  ~VotesSentBy(h, now - Delta)
            OBVIOUS
        <3>1. h > 1 /\ now - Delta = 4
            BY <2>s, <1>m DEF PClock, PViews
        <3>2. ~(fVoteTime[v3][h] >= 0 /\ fVoteTime[v3][h] <= 4)
            BY <3>1, <2>s DEF PFaulty
        <3>3. ~(voteTime[v2][h] >= 0 /\ voteTime[v2][h] <= 4) \/ ~(voteTime[v1][h] >= 0 /\ voteTime[v1][h] <= 4)
            BY <3>1, <2>s DEF PVotes2, PVotes1
        <3> QED BY <3>1, <3>2, <3>3, NotSentBy
    <2>3. ENABLED <<B>>_lvars
        BY <1>33, <2>1, <2>2, ExpandENABLED DEF Tick, lvars, vars
    <2>4. ENABLED <<B>>_lvars => ENABLED <<Prefix>>_lvars
        BY ENABLEDrules DEF Prefix, PrefixStep
    <2> QED BY <2>3, <2>4
<1> QED BY <1>p, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17, <1>18, <1>19, <1>20, <1>21, <1>22, <1>23, <1>24, <1>25, <1>26, <1>27, <1>28, <1>29, <1>30, <1>31, <1>32, <1>33

(**************************************************************************)
(* The strategy is never stuck: in every state that satisfies the         *)
(* invariant, its next step is enabled.                                   *)
(**************************************************************************)
THEOREM LadderEnabled == IndInv => ENABLED <<LNext>>_lvars
<1> SUFFICES ASSUME IndInv
             PROVE  ENABLED <<LNext>>_lvars
    OBVIOUS
<1>ty. pc \in {"pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"} /\ Last \in BOOLEAN
    BY DEF IndInv, LTypes, Last, Two
<1>1. \/ ENABLED <<Prefix>>_lvars
      \/ ENABLED <<TakeDec>>_lvars
      \/ ENABLED <<TakeV0>>_lvars
      \/ ENABLED <<RecvV2>>_lvars
      \/ ENABLED <<RecvV1>>_lvars
      \/ ENABLED <<RecvV0>>_lvars
      \/ ENABLED <<Complete>>_lvars
      \/ ENABLED <<FinalizeNext>>_lvars
      \/ ENABLED <<SecondUnit>>_lvars
      \/ ENABLED <<NextIteration>>_lvars
    BY <1>ty, EnabledPrefix, EnabledTakeDec, EnabledTakeV0, EnabledRecvV2, EnabledRecvV1, EnabledRecvV0, EnabledComplete, EnabledFinalizeNext, EnabledSecondUnit, EnabledNextIteration
<1>2. ENABLED <<Prefix>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>3. ENABLED <<TakeDec>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>4. ENABLED <<TakeV0>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>5. ENABLED <<RecvV2>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>6. ENABLED <<RecvV1>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>7. ENABLED <<RecvV0>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>8. ENABLED <<Complete>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>9. ENABLED <<FinalizeNext>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>10. ENABLED <<SecondUnit>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1>11. ENABLED <<NextIteration>>_lvars => ENABLED <<LNext>>_lvars
    BY ENABLEDrules DEF LNext, Iteration
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11

(**************************************************************************)
(* The lag exceeds every bound                                            *)
(**************************************************************************)

(**************************************************************************)
(* The strategy is at position $m$: the prefix has taken $m$ steps, or    *)
(* the iterations are at the step of that number, where each iteration    *)
(* has room for 14 steps, 8 in its first and 6 in its second time unit.   *)
(**************************************************************************)
At(m) ==
    \/ pc = "pre" /\ m = pre
    \/ pc = "rjd" /\ m = 33 + 14 * iter
    \/ pc = "rj0" /\ m = 34 + 14 * iter
    \/ pc = "rf2" /\ m = 35 + 14 * iter + (IF sec THEN 6 ELSE 0)
    \/ pc = "rf1" /\ m = 36 + 14 * iter + (IF sec THEN 6 ELSE 0)
    \/ pc = "rf0" /\ m = 37 + 14 * iter + (IF sec THEN 6 ELSE 0)
    \/ pc = "fv" /\ m = 38 + 14 * iter + (IF sec THEN 6 ELSE 0)
    \/ pc = "fin" /\ m = 39 + 14 * iter + (IF sec THEN 6 ELSE 0)
    \/ pc = "tick" /\ m = 40 + 14 * iter + (IF sec THEN 6 ELSE 0)

(**************************************************************************)
(* The strategy is at position $n$ or beyond.                             *)
(**************************************************************************)
Beyond(n) == \E m \in Nat : m >= n /\ At(m)

(**************************************************************************)
(* The strategy is always at some position, and a position beyond         *)
(* $46 + 14 k$ lies in an iteration after the first $k$.                  *)
(**************************************************************************)
LEMMA PositionFacts ==
ASSUME IndInv
PROVE  /\ Beyond(0)
       /\ \A m \in Nat : At(m) => m <= 46 + 14 * iter
<1>1. /\ pc \in {"pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"}
      /\ pre \in 0..33 /\ iter \in Nat /\ sec \in BOOLEAN
      /\ pc = "pre" => pre \in 0..32
    BY DEF IndInv, LTypes, PrefixInv
<1>2. \E m \in Nat : At(m)
    <2> DEFINE s == IF sec THEN 6 ELSE 0
               m == CASE pc = "pre" -> pre
                      [] pc = "rjd" -> 33 + 14 * iter
                      [] pc = "rj0" -> 34 + 14 * iter
                      [] pc = "rf2" -> 35 + 14 * iter + s
                      [] pc = "rf1" -> 36 + 14 * iter + s
                      [] pc = "rf0" -> 37 + 14 * iter + s
                      [] pc = "fv" -> 38 + 14 * iter + s
                      [] pc = "fin" -> 39 + 14 * iter + s
                      [] pc = "tick" -> 40 + 14 * iter + s
    <2>1. m \in Nat /\ At(m)
        BY <1>1 DEF At
    <2> QED BY <2>1
<1>3. \A m \in Nat : At(m) => m <= 46 + 14 * iter
    BY <1>1 DEF At
<1> QED BY <1>2, <1>3 DEF Beyond

(**************************************************************************)
(* Every step of the strategy that changes a variable moves it to a later *)
(* position.                                                              *)
(**************************************************************************)
LEMMA PositionStep ==
ASSUME IndInv, NEW n \in Nat, At(n), <<LNext>>_lvars
PROVE  Beyond(n + 1)'
<1>t. /\ pc \in {"pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"}
      /\ pre \in 0..33 /\ iter \in Nat /\ sec \in BOOLEAN
    BY DEF IndInv, LTypes
<1>s. \A m \in Nat : m > n /\ At(m)' => Beyond(n + 1)'
    BY DEF Beyond
<1>1. CASE Prefix
    <2>1. /\ pc = "pre" /\ pre \in 0..32 /\ pre' = pre + 1
          /\ pc' = (IF pre = 32 THEN "rjd" ELSE "pre") /\ iter' = iter
        BY <1>1 DEF Prefix
    <2>2. n = pre /\ iter = 0
        BY <2>1 DEF At, IndInv, PrefixInv
    <2>3. n + 1 \in Nat /\ n + 1 > n /\ At(n + 1)'
        BY <2>1, <2>2 DEF At
    <2> QED BY <2>3, <1>s
<1>2. CASE TakeDec \/ TakeV0 \/ RecvV2 \/ RecvV1 \/ Complete \/ FinalizeNext \/ SecondUnit
    <2>1. /\ iter' = iter
          /\ \/ pc = "rjd" /\ pc' = "rj0" /\ sec' = sec
             \/ pc = "rj0" /\ pc' = "rf2" /\ sec' = sec /\ sec = FALSE
             \/ pc = "rf2" /\ pc' = "rf1" /\ sec' = sec
             \/ pc = "rf1" /\ pc' = "rf0" /\ sec' = sec
             \/ pc = "fv" /\ pc' = "fin" /\ sec' = sec
             \/ pc = "fin" /\ pc' = "tick" /\ sec' = sec
             \/ pc = "tick" /\ pc' = "rf2" /\ sec = FALSE /\ sec' = TRUE
        BY <1>2, <1>t DEF TakeDec, TakeV0, RecvV2, RecvV1, Complete, FinalizeNext, SecondUnit, Last, IndInv, LoopInv, Control
    <2>2. n + 1 \in Nat /\ n + 1 > n /\ At(n + 1)'
        BY <2>1, <1>t DEF At
    <2> QED BY <2>2, <1>s
<1>3. CASE RecvV0
    <2>1. pc = "rf0" /\ (pc' = "fv" \/ pc' = "fin") /\ iter' = iter /\ sec' = sec
        BY <1>3 DEF RecvV0
    <2>2. n = 37 + 14 * iter + (IF sec THEN 6 ELSE 0)
        BY <2>1 DEF At
    <2>3. CASE pc' = "fv"
        <3>1. n + 1 \in Nat /\ n + 1 > n /\ At(n + 1)'
            BY <2>1, <2>2, <2>3, <1>t DEF At
        <3> QED BY <3>1, <1>s
    <2>4. CASE pc' = "fin"
        <3>1. n + 2 \in Nat /\ n + 2 > n /\ At(n + 2)'
            BY <2>1, <2>2, <2>4, <1>t DEF At
        <3> QED BY <3>1, <1>s
    <2> QED BY <2>1, <2>3, <2>4
<1>4. CASE NextIteration
    <2>1. pc = "tick" /\ pc' = "rjd" /\ iter' = iter + 1
        BY <1>4 DEF NextIteration
    <2>2. n <= 46 + 14 * iter
        BY <2>1, <1>t DEF At
    <2>3. PICK k \in Nat : k = 47 + 14 * iter
        BY <1>t
    <2>4. k > n /\ At(k)'
        BY <2>1, <2>2, <2>3, <1>t DEF At
    <2> QED BY <2>4, <1>s
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF LNext, Iteration

(**************************************************************************)
(* If the strategy keeps taking steps, it leaves every position: its next *)
(* step is enabled (LadderEnabled) and leads to a later position.         *)
(**************************************************************************)
LEMMA PositionProgress ==
ASSUME NEW n, n \in Nat
PROVE  FairLadderSpec => (IndInv /\ At(n) ~> Beyond(n + 1))
<1>1. IndInv /\ At(n) /\ [LNext]_lvars => (IndInv /\ At(n))' \/ Beyond(n + 1)'
    <2> SUFFICES ASSUME IndInv, At(n), [LNext]_lvars
                 PROVE  (IndInv /\ At(n))' \/ Beyond(n + 1)'
        OBVIOUS
    <2>1. IndInv'
        BY IndInvStep
    <2>2. CASE <<LNext>>_lvars
        BY <2>2, PositionStep
    <2>3. CASE UNCHANGED lvars
        BY <2>1, <2>3 DEF At, lvars
    <2> QED BY <2>2, <2>3
<1>2. IndInv /\ At(n) /\ <<LNext>>_lvars => Beyond(n + 1)'
    BY PositionStep
<1> QED BY <1>1, <1>2, LadderEnabled, PTL DEF FairLadderSpec, LadderSpec, LadderFairness

(**************************************************************************)
(* If the strategy keeps taking steps, it gets beyond every position, by  *)
(* induction on the position.                                             *)
(**************************************************************************)
Reaches(n) == FairLadderSpec => <>Beyond(n)

LEMMA EventuallyBeyond == \A n \in Nat : Reaches(n)
<1>f. ASSUME NEW n, n \in Nat
      PROVE  FairLadderSpec => /\ [](Beyond(n) => At(n) \/ Beyond(n + 1))
                           /\ (IndInv /\ At(n) ~> Beyond(n + 1))
    <2> USE <1>f
    <2>1. Beyond(n) => At(n) \/ Beyond(n + 1)
        BY DEF Beyond
    <2>2. FairLadderSpec => (IndInv /\ At(n) ~> Beyond(n + 1))
        BY PositionProgress
    <2> QED BY <2>1, <2>2, PTL
<1>1. Reaches(0)
    <2>1. IndInv => Beyond(0)
        BY PositionFacts
    <2> QED BY <2>1, IndInvTheorem, PTL DEF Reaches, FairLadderSpec
<1>2. ASSUME NEW n \in Nat, Reaches(n)
      PROVE  Reaches(n + 1)
    <2>1. FairLadderSpec => /\ [](Beyond(n) => At(n) \/ Beyond(n + 1))
                        /\ (IndInv /\ At(n) ~> Beyond(n + 1))
        BY <1>f
    <2> QED BY <1>2, <2>1, IndInvTheorem, PTL DEF Reaches, FairLadderSpec
<1> QED BY <1>1, <1>2, NatInduction, Isa

(**************************************************************************)
(* The lag has no bound: if the strategy keeps taking steps, then for     *)
(* every $a$, the lag eventually exceeds $a$. Every behavior of the       *)
(* strategy is a behavior of Spec (LadderRefinesSpec).                    *)
(**************************************************************************)
THEOREM NoLagBound == FairLadderSpec => \A a \in Nat : <>~LagBound(a)
<1> SUFFICES ASSUME NEW a, a \in Nat
             PROVE  FairLadderSpec => <>~LagBound(a)
    OBVIOUS
<1> DEFINE n == 47 + 28 * a
<1>1. n \in Nat
    OBVIOUS
<1>2. Reaches(n)
    BY <1>1, EventuallyBeyond
<1>3. IndInv /\ Beyond(n) => ~LagBound(a)
    <2> SUFFICES ASSUME IndInv, Beyond(n)
                 PROVE  ~LagBound(a)
        OBVIOUS
    <2>1. PICK m \in Nat : m >= n /\ At(m)
        BY DEF Beyond
    <2>2. m <= 46 + 14 * iter /\ iter \in Nat
        BY <2>1, PositionFacts DEF IndInv, LTypes
    <2>3. Completed > 2 * a
        BY <2>1, <2>2 DEF Completed
    <2> QED BY <2>3, LagFromInv
<1> HIDE DEF n
<1> QED BY <1>2, <1>3, IndInvTheorem, PTL DEF Reaches, FairLadderSpec

(**************************************************************************)
(* The strategy is fair                                                   *)
(**************************************************************************)

(**************************************************************************)
(* Each iteration hands out the justification of one height, from 3 on.   *)
(**************************************************************************)
RecIter == rec = iter + 3

THEOREM RecIterTheorem == LadderSpec => []RecIter
<1>1. LInit => RecIter
    BY DEF LInit, RecIter
<1>2. IndInv /\ RecIter /\ [LNext]_lvars => RecIter'
    <2> SUFFICES ASSUME IndInv, RecIter, [LNext]_lvars
                 PROVE  RecIter'
        OBVIOUS
    <2>1. rec \in Nat /\ iter \in Nat
        BY DEF IndInv, LTypes
    <2>2. CASE NextIteration
        BY <2>1, <2>2 DEF NextIteration, RecIter
    <2>3. CASE ~NextIteration
        BY <2>3 DEF LNext, Prefix, Iteration, TakeDec, TakeV0, RecvV2, RecvV1, RecvV0, Complete, FinalizeNext, SecondUnit, lvars, RecIter
    <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2, IndInvTheorem, PTL DEF LadderSpec

(**************************************************************************)
(* Once the strategy is beyond a position, it stays beyond it.            *)
(**************************************************************************)
LEMMA BeyondStable ==
ASSUME IndInv, NEW n \in Nat, Beyond(n), [LNext]_lvars
PROVE  Beyond(n)'
<1>1. PICK m \in Nat : m >= n /\ At(m)
    BY DEF Beyond
<1>2. CASE <<LNext>>_lvars
    <2>1. Beyond(m + 1)'
        BY <1>1, <1>2, PositionStep
    <2> QED BY <2>1, <1>1 DEF Beyond
<1>3. CASE UNCHANGED lvars
    <2>1. At(m)'
        BY <1>1, <1>3 DEF At, lvars
    <2> QED BY <2>1, <1>1 DEF Beyond
<1> QED BY <1>2, <1>3

Settles(n) == FairLadderSpec => <>[]Beyond(n)

LEMMA EventuallySettles == \A n \in Nat : Settles(n)
<1> SUFFICES ASSUME NEW n, n \in Nat
             PROVE  Settles(n)
    OBVIOUS
<1>1. IndInv /\ Beyond(n) /\ [LNext]_lvars => Beyond(n)'
    BY BeyondStable
<1>2. Reaches(n)
    BY EventuallyBeyond
<1> QED BY <1>1, <1>2, IndInvTheorem, PTL DEF Settles, Reaches, FairLadderSpec, LadderSpec

(**************************************************************************)
(* Beyond position $47 + 14 h$, the strategy has completed more than $h$  *)
(* iterations, so every honest validator holds $h$ or a higher height,    *)
(* both finalized and justified.                                          *)
(**************************************************************************)
LEMMA FarViews ==
ASSUME IndInv, RecIter, NEW h \in Nat, Beyond(47 + 14 * h)
PROVE  \A v \in HonestValidators : h <= bestFinalized[v] /\ h <= bestJustified[v]
<1>ty. LTypes
    BY DEF IndInv
<1>1. PICK m \in Nat : m >= 47 + 14 * h /\ At(m)
    BY DEF Beyond
<1>2. m <= 46 + 14 * iter /\ iter \in Nat
    BY <1>1, PositionFacts, <1>ty DEF LTypes
<1>3. iter >= h + 1
    BY <1>1, <1>2
<1>4. pc /= "pre"
    BY <1>3 DEF IndInv, PrefixInv
<1>5. JustifiedViews /\ Current
    BY <1>4 DEF IndInv, LoopInv
<1>6. rec = iter + 3 /\ rec \in Nat
    BY <1>ty DEF RecIter, LTypes
<1>7. HonestValidators = {v0, v1, v2} /\ {Dec(rec), Oth(rec)} = {v1, v2}
    BY <1>6, DecFacts, ParameterFacts
<1>8. \A v \in HonestValidators : bestJustified[v] >= rec - 2
    BY <1>5, <1>6, <1>7, <1>ty DEF JustifiedViews, LTypes
<1>9. \A v \in HonestValidators : bestFinalized[v] >= bestJustified[v] + 3
    BY <1>5, <1>ty DEF Current, LTypes
<1> QED BY <1>3, <1>6, <1>8, <1>9, <1>ty DEF LTypes

(**************************************************************************)
(* An honest validator cannot receive a height at or below the one it     *)
(* holds.                                                                 *)
(**************************************************************************)
LEMMA DisabledReceive ==
ASSUME NEW v \in HonestValidators, NEW h \in Heights, bestFinalized[v] \in Nat, bestJustified[v] \in Nat
PROVE  /\ h <= bestFinalized[v] => ~ENABLED <<ReceiveFinalized(v, h)>>_vars
       /\ h <= bestJustified[v] => ~ENABLED <<ReceiveJustified(v, h)>>_vars
<1> USE DEF Heights
<1>1. h <= bestFinalized[v] => ~ENABLED <<ReceiveFinalized(v, h)>>_vars
    BY ExpandENABLED DEF ReceiveFinalized, castVote, vars
<1>2. h <= bestJustified[v] => ~ENABLED <<ReceiveJustified(v, h)>>_vars
    BY ExpandENABLED DEF ReceiveJustified, castVote, vars
<1> QED BY <1>1, <1>2

(**************************************************************************)
(* Weak fairness of the receive actions: the receive actions of every     *)
(* honest validator for every height are eventually disabled forever.     *)
(**************************************************************************)
LEMMA FairReceive ==
ASSUME NEW v, v \in HonestValidators, NEW h, h \in Heights
PROVE  FairLadderSpec => WF_vars(ReceiveFinalized(v, h)) /\ WF_vars(ReceiveJustified(v, h))
<1> DEFINE n == 47 + 14 * h
<1>1. n \in Nat
    BY DEF Heights
<1>2. Settles(n)
    BY <1>1, EventuallySettles
<1>3. IndInv /\ RecIter /\ Beyond(n) =>
          ~ENABLED <<ReceiveFinalized(v, h)>>_vars /\ ~ENABLED <<ReceiveJustified(v, h)>>_vars
    <2> SUFFICES ASSUME IndInv, RecIter, Beyond(n)
                 PROVE  ~ENABLED <<ReceiveFinalized(v, h)>>_vars /\ ~ENABLED <<ReceiveJustified(v, h)>>_vars
        OBVIOUS
    <2>1. h <= bestFinalized[v] /\ h <= bestJustified[v]
        BY FarViews DEF Heights
    <2>2. bestFinalized[v] \in Nat /\ bestJustified[v] \in Nat
        BY DEF IndInv, LTypes
    <2> QED BY <2>1, <2>2, DisabledReceive
<1> HIDE DEF n
<1> QED BY <1>2, <1>3, IndInvTheorem, RecIterTheorem, PTL DEF Settles, FairLadderSpec

(**************************************************************************)
(* The number of steps of the strategy until its next Tick step: the      *)
(* remaining steps of the prefix and of the current time unit.            *)
(**************************************************************************)
RankOf(p, q) ==
    CASE p = "pre" -> 40 - q
      [] p = "rjd" -> 7
      [] p = "rj0" -> 6
      [] p = "rf2" -> 5
      [] p = "rf1" -> 4
      [] p = "rf0" -> 3
      [] p = "fv" -> 2
      [] p = "fin" -> 1
      [] p = "tick" -> 0

Rank == RankOf(pc, pre)

LEMMA RankFacts ==
ASSUME IndInv
PROVE  /\ Rank \in 0..40
       /\ IndInv' => Rank' \in 0..40
BY DEF IndInv, LTypes, PrefixInv, Rank, RankOf

(**************************************************************************)
(* Every step of the strategy is a Tick step or lowers the rank.          *)
(**************************************************************************)
LEMMA RankStep ==
ASSUME IndInv, <<LNext>>_lvars
PROVE  Rank' < Rank \/ <<Tick>>_vars
<1>ty. /\ pc \in {"pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"}
       /\ pre \in 0..33 /\ now \in Nat
       /\ pc = "pre" => pre \in 0..32
    BY DEF IndInv, LTypes, PrefixInv
<1>1. CASE Prefix
    BY <1>1, <1>ty DEF Prefix, Rank, RankOf
<1>2. CASE TakeDec \/ TakeV0 \/ RecvV2 \/ RecvV1 \/ RecvV0 \/ Complete \/ FinalizeNext
    BY <1>2 DEF TakeDec, TakeV0, RecvV2, RecvV1, RecvV0, Complete, FinalizeNext, Rank, RankOf
<1>3. CASE SecondUnit \/ NextIteration
    <2>1. Tick
        BY <1>3 DEF SecondUnit, NextIteration
    <2>2. now' /= now
        BY <2>1, <1>ty DEF Tick
    <2> QED BY <2>1, <2>2 DEF vars
<1> QED BY <1>1, <1>2, <1>3 DEF LNext, Iteration

(**************************************************************************)
(* From every state of rank at most $d$, a Tick step eventually follows,  *)
(* by induction on $d$.                                                   *)
(**************************************************************************)
TickAhead(d) == FairLadderSpec => [](IndInv /\ Rank <= d => <><<Tick>>_vars)

LEMMA TickAheadStep ==
ASSUME NEW d, d \in Int
PROVE  TickAhead(d) => TickAhead(d + 1)
<1>1. IndInv /\ Rank <= d + 1 /\ [LNext]_lvars => (IndInv /\ Rank <= d + 1)' \/ <<Tick>>_vars
    <2> SUFFICES ASSUME IndInv, Rank <= d + 1, [LNext]_lvars, ~<<Tick>>_vars
                 PROVE  (IndInv /\ Rank <= d + 1)'
        OBVIOUS
    <2>1. IndInv'
        BY IndInvStep
    <2>2. CASE <<LNext>>_lvars
        BY <2>2, <2>1, RankStep, RankFacts
    <2>3. CASE UNCHANGED lvars
        BY <2>3, <2>1 DEF Rank, RankOf, lvars
    <2> QED BY <2>2, <2>3
<1>2. IndInv /\ Rank <= d + 1 /\ <<LNext>>_lvars => (IndInv /\ Rank <= d)' \/ <<Tick>>_vars
    <2> SUFFICES ASSUME IndInv, Rank <= d + 1, <<LNext>>_lvars, ~<<Tick>>_vars
                 PROVE  (IndInv /\ Rank <= d)'
        OBVIOUS
    <2>1. IndInv'
        BY IndInvStep
    <2> QED BY <2>1, RankStep, RankFacts
<1> QED BY <1>1, <1>2, LadderEnabled, IndInvTheorem, PTL DEF TickAhead, FairLadderSpec, LadderSpec, LadderFairness

LEMMA TickAheadAll == \A d \in Nat : TickAhead(d)
<1>1. TickAhead(-1)
    <2>1. ~(IndInv /\ Rank <= -1)
        BY RankFacts
    <2> QED BY <2>1, PTL DEF TickAhead
<1> HIDE DEF TickAhead
<1>2. TickAhead(0)
    <2>1. TickAhead(-1) => TickAhead(-1 + 1)
        BY TickAheadStep
    <2> QED BY <1>1, <2>1
<1>3. ASSUME NEW d \in Nat, TickAhead(d)
      PROVE  TickAhead(d + 1)
    BY <1>3, TickAheadStep
<1> QED BY <1>2, <1>3, NatInduction, Isa

(**************************************************************************)
(* Weak fairness of Tick: the strategy takes Tick steps forever.          *)
(**************************************************************************)
LEMMA FairTick == FairLadderSpec => WF_vars(Tick)
<1>1. TickAhead(40)
    BY TickAheadAll
<1>2. IndInv => IndInv /\ Rank <= 40
    BY RankFacts
<1> QED BY <1>1, <1>2, IndInvTheorem, PTL DEF TickAhead, FairLadderSpec

(**************************************************************************)
(* The fairness part of the refinement: every behavior of the strategy in *)
(* which it keeps taking steps satisfies the fairness condition of the    *)
(* real-time model with faulty votes.                                     *)
(**************************************************************************)
THEOREM LadderImpliesFairness == FairLadderSpec => Fairness
<1>1. \A v \in HonestValidators, h \in Heights :
          FairLadderSpec => WF_vars(ReceiveFinalized(v, h)) /\ WF_vars(ReceiveJustified(v, h))
    BY FairReceive
<1> QED BY <1>1, FairTick, Isa DEF Fairness

(**************************************************************************)
(* Every behavior of the strategy in which it keeps taking steps is a     *)
(* behavior of the real-time model with faulty votes that satisfies its   *)
(* fairness condition: the safety part LadderRefinesSpec and the fairness *)
(* part LadderImpliesFairness together.                                   *)
(**************************************************************************)
THEOREM LadderRefinesFairSpec == FairLadderSpec => FairSpec
BY LadderRefinesSpec, LadderImpliesFairness DEF FairSpec, FairLadderSpec

(**************************************************************************)
(* The results together: every behavior in which the strategy keeps       *)
(* taking steps is a behavior of the real-time model with faulty votes    *)
(* that satisfies its fairness condition, and in which the lag eventually *)
(* exceeds every bound. Such behaviors exist, since the weak fairness     *)
(* condition of FairLadderSpec is on a subaction of its next-state        *)
(* relation, so that FairLadderSpec is machine closed: every finite       *)
(* behavior that satisfies LadderSpec is the prefix of a behavior that    *)
(* satisfies FairLadderSpec. So LagBound(a) is an invariant of FairSpec   *)
(* for no natural number $a$.                                             *)
(**************************************************************************)
THEOREM LagUnbounded == FairLadderSpec => FairSpec /\ \A a \in Nat : <>~LagBound(a)
BY LadderRefinesFairSpec, NoLagBound

=============================================================================
