--------------------- MODULE Beefy_proofs ----------------------------------
(**************************************************************************)
(* TLAPS proof that IndInv (Beefy_inductive.tla) is an inductive          *)
(* invariant of Spec (IndInvTheorem), and the safety theorems that follow *)
(* from it. IndInvTheorem follows from InitIndInv and IndInvStep, which   *)
(* splits a step of [Next]_vars into the actions of Next and stuttering,  *)
(* each preserved by its own lemma.                                       *)
(**************************************************************************)
EXTENDS Beefy, TLAPS, Beefy_inductive, FiniteSetTheorems, NaturalsInduction

(**************************************************************************)
(* The finalized chain                                                    *)
(**************************************************************************)

(**************************************************************************)
(* Every non-empty set of blocks has a block of minimum height, by the    *)
(* well-ordering of Nat (SmallestNatural). No finiteness of Blocks is     *)
(* needed.                                                                *)
(**************************************************************************)
LEMMA MinHeightExists ==
ASSUME TypeOK, NEW S \in SUBSET Blocks, S /= {}
PROVE  \E b \in S : \A c \in S : height[b] <= height[c]
<1> USE DEF TypeOK, Heights
<1> DEFINE Q(k) == \E b \in S : height[b] = k
<1>1. PICK b0 \in S : height[b0] \in Nat
    OBVIOUS
<1>2. PICK m \in Nat : Q(m) /\ \A k \in 0 .. m - 1 : ~Q(k)
    <2>1. Q(height[b0])
        OBVIOUS
    <2> HIDE DEF Q
    <2> QED BY <1>1, <2>1, SmallestNatural, Isa
<1>3. PICK b \in S : height[b] = m
    BY <1>2
<1>4. \A c \in S : m <= height[c]
    <2> SUFFICES ASSUME NEW c \in S
                 PROVE  m <= height[c]
        OBVIOUS
    <2>1. height[c] \in Nat /\ Q(height[c])
        OBVIOUS
    <2>2. ~(height[c] \in 0 .. m - 1)
        BY <1>2
    <2> QED BY <2>2
<1> QED BY <1>3, <1>4

(**************************************************************************)
(* Epochs do not decrease along the finalized chain. By induction on the  *)
(* height difference $k$: a finalized block at height                     *)
(* $height[b1] + k + 1$ has a finalized parent at height                  *)
(* $height[b1] + k$ in the same or an earlier epoch                       *)
(* (NonGenesisParentExists), and for $k = 0$ the two blocks coincide      *)
(* (UniqueBlockHeights).                                                  *)
(**************************************************************************)
LEMMA EpochMonotoneFromInv ==
ASSUME TypeOK, NonGenesisParentExists, UniqueBlockHeights
PROVE  EpochMonotone
<1> USE DEF TypeOK, Heights, Epochs
<1> DEFINE P(k) == \A b1, b2 \in Blocks :
                       Finalized(b1) /\ Finalized(b2) /\ height[b2] = height[b1] + k
                       => epoch[b1] <= epoch[b2]
<1>1. P(0)
    BY DEF UniqueBlockHeights
<1>2. ASSUME NEW k \in Nat, P(k)
      PROVE  P(k + 1)
    <2> SUFFICES ASSUME NEW b1 \in Blocks, NEW b2 \in Blocks,
                        Finalized(b1), Finalized(b2), height[b2] = height[b1] + (k + 1)
                 PROVE  epoch[b1] <= epoch[b2]
        OBVIOUS
    <2>1. /\ parent[b2] \in Blocks
          /\ Finalized(parent[b2])
          /\ height[parent[b2]] = height[b1] + k
          /\ epoch[parent[b2]] <= epoch[b2]
        BY DEF NonGenesisParentExists, ValidParent, Finalized, Proposed
    <2> QED BY <2>1, <1>2
<1>3. \A k \in Nat : P(k)
    BY <1>1, <1>2, NatInduction, Isa
<1> QED
    <2> SUFFICES ASSUME NEW b1 \in Blocks, NEW b2 \in Blocks,
                        Finalized(b1), Finalized(b2), height[b1] <= height[b2]
                 PROVE  epoch[b1] <= epoch[b2]
        BY DEF EpochMonotone
    <2>1. height[b2] - height[b1] \in Nat /\ height[b2] = height[b1] + (height[b2] - height[b1])
        OBVIOUS
    <2> QED BY <1>3, <2>1

(**************************************************************************)
(* The finalized chain has no gaps. By induction on the height difference *)
(* $d$: a finalized block at height $h + d + 1$ has a finalized parent at *)
(* height $h + d$ (NonGenesisParentExists). The liveness proofs use this  *)
(* lemma.                                                                 *)
(**************************************************************************)
LEMMA FinalizedChainCompleteFromInv ==
ASSUME TypeOK, NonGenesisParentExists
PROVE  FinalizedChainComplete
<1> USE DEF TypeOK, Heights
<1> DEFINE P(d) == \A b \in Blocks : \A h \in Nat :
                       Finalized(b) /\ height[b] = h + d
                       => \E c \in Blocks : height[c] = h /\ Finalized(c)
<1>1. P(0)
    OBVIOUS
<1>2. ASSUME NEW d \in Nat, P(d)
      PROVE  P(d + 1)
    <2> SUFFICES ASSUME NEW b \in Blocks, NEW h \in Nat, Finalized(b), height[b] = h + (d + 1)
                 PROVE  \E c \in Blocks : height[c] = h /\ Finalized(c)
        OBVIOUS
    <2>1. /\ parent[b] \in Blocks /\ height[parent[b]] \in Nat
          /\ Finalized(parent[b]) /\ height[b] = height[parent[b]] + 1
        BY DEF NonGenesisParentExists, ValidParent, Finalized, Proposed
    <2>2. height[parent[b]] = h + d
        BY <2>1
    <2> QED BY <1>2, <2>1, <2>2
<1>3. \A d \in Nat : P(d)
    BY <1>1, <1>2, NatInduction, Isa
<1> QED
    <2> SUFFICES ASSUME NEW b \in Blocks, Finalized(b), NEW h \in Nat, h <= height[b]
                 PROVE  \E c \in Blocks : height[c] = h /\ Finalized(c)
        BY DEF FinalizedChainComplete
    <2>1. height[b] - h \in Nat /\ height[b] = h + (height[b] - h)
        OBVIOUS
    <2> QED BY <1>3, <2>1

(**************************************************************************)
(* Mandatory blocks                                                       *)
(**************************************************************************)

(**************************************************************************)
(* No mandatory block $c$ lies above a finalized block $m$ and at or      *)
(* below a finalized block $f$ of the same epoch as $m$: by               *)
(* EpochMonotone, $c$ would lie in that epoch too, so it would not be the *)
(* lowest finalized block of its epoch.                                   *)
(**************************************************************************)
LEMMA NoMandatoryWithinEpoch ==
ASSUME TypeOK, EpochMonotone, NEW m \in Blocks, NEW f \in Blocks, NEW c \in Blocks,
       Finalized(m), Finalized(f), epoch[m] = epoch[f], IsMandatory(c),
       height[m] < height[c], height[c] <= height[f]
PROVE  FALSE
BY DEF TypeOK, Heights, Epochs, EpochMonotone, IsMandatory

(**************************************************************************)
(* If the finalized block $f$ lies in a later epoch than the mandatory    *)
(* block $m$, then MandatoryAfter(m, f) is the next mandatory block after *)
(* $m$: it is a mandatory block of a later epoch, above $m$, and no       *)
(* mandatory block lies strictly between $m$ and it. Block $f$ is a       *)
(* candidate of its CHOOSE, so a candidate of minimum height exists       *)
(* (MinHeightExists).                                                     *)
(**************************************************************************)
LEMMA MandatoryAfterFacts ==
ASSUME TypeOK, EpochMonotone, NEW m \in Blocks, IsMandatory(m),
       NEW f \in Blocks, Finalized(f), epoch[f] > epoch[m]
PROVE  LET n == MandatoryAfter(m, f)
       IN  /\ n \in Blocks
           /\ IsMandatory(n)
           /\ epoch[m] < epoch[n]
           /\ height[m] < height[n]
           /\ \A c \in Blocks : IsMandatory(c) /\ height[m] < height[c] => height[n] <= height[c]
<1> USE DEF TypeOK, Heights, Epochs
<1> DEFINE B == {b \in Blocks : epoch[b] > epoch[m] /\ Finalized(b) /\ height[b] <= height[f]}
           n == MandatoryAfter(m, f)
<1>1. n \in B /\ \A c \in B : height[n] <= height[c]
    <2>1. f \in B
        OBVIOUS
    <2>2. \E b \in B : \A c \in B : height[b] <= height[c]
        BY <2>1, MinHeightExists
    <2> QED BY <2>2 DEF MandatoryAfter
<1>3. height[m] < height[n]
    <2>1. n \in Blocks /\ Finalized(n) /\ Finalized(m) /\ epoch[m] < epoch[n]
        BY <1>1 DEF IsMandatory
    <2>2. ~(height[n] <= height[m])
        BY <2>1 DEF EpochMonotone
    <2> QED BY <2>1, <2>2
<1>4. \A c \in Blocks : IsMandatory(c) /\ height[m] < height[c] => height[n] <= height[c]
    <2> SUFFICES ASSUME NEW c \in Blocks, IsMandatory(c), height[m] < height[c], height[c] < height[n]
                 PROVE  FALSE
        BY <1>1
    <2>1. Finalized(c) /\ Finalized(m) /\ epoch[m] <= epoch[c]
        BY DEF EpochMonotone, IsMandatory
    <2>2. epoch[c] /= epoch[m]
        BY DEF IsMandatory
    <2>3. c \in B
        BY <1>1, <2>1, <2>2
    <2> QED BY <1>1, <2>3
<1> QED BY <1>1, <1>3, <1>4 DEF IsMandatory

(**************************************************************************)
(* The derived properties of the recorded mandatory blocks: by            *)
(* RecordedMandatoryBlocks, the blocks recorded by $v$ are exactly the    *)
(* mandatory blocks up to $bestJustified[v]$, and by                      *)
(* RecordedBlocksJustifiedAndVoted, each of them is justified and $v$ has *)
(* voted for it.                                                          *)
(**************************************************************************)
LEMMA RecordedMandatoryFacts ==
ASSUME IndInv
PROVE  /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
BY DEF IndInv, RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory, IsMandatory

(**************************************************************************)
(* A step in which blocks $j$ and $f$ become the best justified and best  *)
(* finalized blocks of $v$ and updateCurrentMandatory(v, j, f) holds, as  *)
(* in ReceiveFinalized and ReceiveJustified, preserves                    *)
(* CurrentMandatoryPointsToMandatory,                                     *)
(* ActiveRoundsAfterJustifiedCurrentMandatory,                            *)
(* MandatoryEarlierBlocksRecorded, and CurrentMandatoryJustifiedEpoch.    *)
(* Block $j$ is $bestJustified[v]$ (ReceiveFinalized) or satisfies the    *)
(* guard of ReceiveJustified. Then, with $m = currentMandatory[v]$, the   *)
(* condition $j = m \/ m \in mandatoryBlocks[v]$ of                       *)
(* updateCurrentMandatory holds iff $height[m] <= height[j]$: a recorded  *)
(* block lies at or below $bestJustified[v]$                              *)
(* (MandatoryBlocksBelowBestJustified), and $m$ is recorded once          *)
(* $bestJustified[v]$ reaches it                                          *)
(* (MandatoryBlocksJustifiedUpToBestJustified). If                        *)
(* $currentMandatory[v]$ advances from $m$, it advances to the next       *)
(* mandatory block $n$ (MandatoryAfterFacts). The height of $n$ exceeds   *)
(* every active round of $v$, and the height of $j$, since $j$ is         *)
(* $bestJustified[v]$ or lies in the epoch of $m$. Every mandatory block  *)
(* below $n$ lies at or below $m$, hence at or below $j$, so $v$ has      *)
(* recorded it.                                                           *)
(**************************************************************************)
LEMMA UpdateCurrentMandatoryStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW j \in Blocks, NEW f \in Blocks,
       Finalized(j), Finalized(f), height[j] <= height[f],
       height[bestJustified[v]] <= height[j],
       \/ j = bestJustified[v]
       \/ j = currentMandatory[v]
       \/ currentMandatory[v] \in mandatoryBlocks[v] /\ epoch[j] = epoch[currentMandatory[v]],
       bestJustified'[v] = j, bestFinalized'[v] = f,
       activeRounds'[v] \subseteq activeRounds[v],
       mandatoryBlocks[v] \subseteq mandatoryBlocks'[v],
       \A c \in Blocks : IsMandatory(c) /\ height[c] <= height[j] => c \in mandatoryBlocks'[v],
       \A u \in HonestValidators \ {v} :
           /\ bestJustified'[u] = bestJustified[u]
           /\ bestFinalized'[u] = bestFinalized[u]
           /\ activeRounds'[u] = activeRounds[u]
           /\ mandatoryBlocks'[u] = mandatoryBlocks[u],
       UNCHANGED <<height, status, epoch>>,
       updateCurrentMandatory(v, j, f)
PROVE  /\ currentMandatory' \in [HonestValidators -> Blocks]
       /\ \A u \in HonestValidators \ {v} : currentMandatory'[u] = currentMandatory[u]
       /\ CurrentMandatoryPointsToMandatory'
       /\ ActiveRoundsAfterJustifiedCurrentMandatory'
       /\ MandatoryEarlierBlocksRecorded'
       /\ CurrentMandatoryJustifiedEpoch'
<1> USE DEF IndInv, TypeOK, Heights, Epochs
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1> DEFINE m == currentMandatory[v]
           n == MandatoryAfter(m, f)
<1>em. EpochMonotone
    BY EpochMonotoneFromInv
<1>m. IsMandatory(m) /\ Finalized(m) /\ Finalized(bestJustified[v]) /\ Finalized(bestFinalized[v])
    BY DEF CurrentMandatoryPointsToMandatory, IsMandatory, BestBlocksFinalized
<1>man. \A c \in Blocks : IsMandatory(c)' <=> IsMandatory(c)
    BY DEF IsMandatory, Finalized
<1>guard. (j = m \/ m \in mandatoryBlocks[v]) <=> height[m] <= height[j]
    BY <1>m DEF MandatoryBlocksBelowBestJustified, MandatoryBlocksJustifiedUpToBestJustified
<1>v. /\ currentMandatory'[v] \in Blocks
      /\ IsMandatory(currentMandatory'[v])
      /\ height[j] >= height[currentMandatory'[v]] => epoch[f] = epoch[currentMandatory'[v]]
      /\ height[j] < height[currentMandatory'[v]]
         => \A r \in activeRounds'[v] : r <= height[currentMandatory'[v]]
      /\ \A c \in Blocks : IsMandatory(c) /\ height[c] < height[currentMandatory'[v]]
                           => c \in mandatoryBlocks'[v]
    <2>1. CASE ~((j = m \/ m \in mandatoryBlocks[v]) /\ epoch[f] > epoch[m])
        BY <2>1, <1>guard, <1>m, <1>em DEF updateCurrentMandatory, EpochMonotone, ActiveRoundsAfterJustifiedCurrentMandatory, MandatoryEarlierBlocksRecorded
    <2>2. CASE (j = m \/ m \in mandatoryBlocks[v]) /\ epoch[f] > epoch[m]
        <3>0. height[j] >= height[m]
            BY <2>2, <1>guard
        <3>1. currentMandatory'[v] = n
            BY <2>2 DEF updateCurrentMandatory
        <3>2. /\ n \in Blocks /\ IsMandatory(n) /\ epoch[m] < epoch[n] /\ height[m] < height[n]
              /\ \A c \in Blocks : IsMandatory(c) /\ height[m] < height[c] => height[n] <= height[c]
            BY <2>2, <1>m, <1>em, MandatoryAfterFacts
        <3>3. height[j] < height[n]
            <4> SUFFICES ASSUME height[n] <= height[j]
                         PROVE  FALSE
                BY <3>2
            <4>1. epoch[n] <= epoch[j]
                BY <3>2, <1>em DEF EpochMonotone, IsMandatory
            <4>2. epoch[j] <= epoch[m]
                <5>1. CASE j = bestJustified[v]
                    <6>1. epoch[bestFinalized[v]] = epoch[m]
                        BY <3>0, <5>1 DEF CurrentMandatoryJustifiedEpoch
                    <6>2. epoch[j] <= epoch[bestFinalized[v]]
                        BY <5>1, <1>m, <1>em DEF BestBlocksFinalized, EpochMonotone
                    <6> QED BY <6>1, <6>2
                <5>2. CASE j = m
                    BY <5>2
                <5>3. CASE m \in mandatoryBlocks[v] /\ epoch[j] = epoch[m]
                    BY <5>3
                <5> QED BY <5>1, <5>2, <5>3
            <4> QED BY <3>2, <4>1, <4>2
        <3>4. \A r \in activeRounds[v] : r < height[n]
            <4> SUFFICES ASSUME NEW r \in activeRounds[v]
                         PROVE  r < height[n]
                OBVIOUS
            <4>1. CASE height[bestJustified[v]] < height[m]
                BY <4>1, <3>2 DEF ActiveRoundsAfterJustifiedCurrentMandatory
            <4>2. CASE height[bestJustified[v]] >= height[m]
                <5>1. epoch[bestFinalized[v]] = epoch[m]
                    BY <4>2 DEF CurrentMandatoryJustifiedEpoch
                <5>2. r <= height[bestFinalized[v]]
                    BY DEF ActiveRoundsBelowBestFinalized
                <5>3. height[bestFinalized[v]] < height[n]
                    <6> SUFFICES ASSUME height[n] <= height[bestFinalized[v]]
                                 PROVE  FALSE
                        BY <3>2
                    <6>1. epoch[n] <= epoch[bestFinalized[v]]
                        BY <3>2, <1>m, <1>em DEF EpochMonotone, IsMandatory
                    <6> QED BY <3>2, <5>1, <6>1
                <5>4. r \in Nat /\ height[bestFinalized[v]] \in Nat /\ height[n] \in Nat
                    BY <3>2
                <5> QED BY <5>2, <5>3, <5>4
            <4> QED BY <4>1, <4>2
        <3> QED BY <3>0, <3>1, <3>2, <3>3, <3>4
    <2> QED BY <2>1, <2>2
<1>1. currentMandatory' \in [HonestValidators -> Blocks]
    BY <1>v DEF updateCurrentMandatory
<1>2. \A u \in HonestValidators \ {v} : currentMandatory'[u] = currentMandatory[u]
    BY DEF updateCurrentMandatory
<1>3. CurrentMandatoryPointsToMandatory'
    BY <1>2, <1>v, <1>man DEF CurrentMandatoryPointsToMandatory
<1>4. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY <1>2, <1>v DEF ActiveRoundsAfterJustifiedCurrentMandatory
<1>5. MandatoryEarlierBlocksRecorded'
    BY <1>2, <1>v, <1>man DEF MandatoryEarlierBlocksRecorded
<1>6. CurrentMandatoryJustifiedEpoch'
    BY <1>2, <1>v DEF CurrentMandatoryJustifiedEpoch
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6

(**************************************************************************)
(* Votes and rounds                                                       *)
(**************************************************************************)

(**************************************************************************)
(* A justified block stays justified in a step that removes no vote and   *)
(* keeps the block finalized: its voters only grow, and every set of      *)
(* validators that contains a quorum is a quorum.                         *)
(**************************************************************************)
LEMMA JustifiedStays ==
ASSUME votes \subseteq votes', NEW c \in Blocks, Justified(c), Finalized(c)'
PROVE  Justified(c)'
BY QuorumAssumption DEF Voters, Justified

(**************************************************************************)
(* The defining equation of the recursive function NextPowerOfTwo. It     *)
(* follows from RecursiveFcnOfNat, since for $x \geq 2$ the value depends *)
(* only on the smaller argument $(x + 1) \div 2$.                         *)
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
(* NextPowerOfTwo yields natural numbers, by strong induction with its    *)
(* defining equation.                                                     *)
(**************************************************************************)
LEMMA NextPowerOfTwoInNat ==
\A x \in Nat : NextPowerOfTwo[x] \in Nat
<1> DEFINE P(n) == NextPowerOfTwo[n] \in Nat
<1>1. ASSUME NEW n \in Nat, \A k \in 0 .. (n - 1) : P(k)
      PROVE  P(n)
    BY <1>1, NextPowerOfTwoDef
<1>2. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

(**************************************************************************)
(* The powers of two: $Pow2[i] = 2^i$. Together with Jump below, it       *)
(* states the power-of-two jump of the paper in TLA+.                     *)
(**************************************************************************)
Pow2[i \in Nat] == IF i = 0 THEN 1 ELSE 2 * Pow2[i - 1]

(**************************************************************************)
(* The power-of-two jump of the paper for a distance $d \geq 1$ between   *)
(* the heights of the best finalized and the best justified block: $1$    *)
(* if $d = 1$, and otherwise the largest power of two less than $d$.      *)
(* VoteNonMandatory computes it as $NextPowerOfTwo[(d + 1) \div 2]$       *)
(* instead, which JumpIsNextPowerOfTwo shows to be equal.                 *)
(**************************************************************************)
Jump(d) == IF d = 1 THEN 1
           ELSE CHOOSE J \in {Pow2[i] : i \in Nat} :
                  J < d /\ \A i \in Nat : Pow2[i] < d => Pow2[i] <= J

(**************************************************************************)
(* The defining equation of Pow2, as for NextPowerOfTwo.                  *)
(**************************************************************************)
LEMMA Pow2Def ==
    Pow2 = [i \in Nat |-> IF i = 0 THEN 1 ELSE 2 * Pow2[i - 1]]
<1> DEFINE Def(g, n) == IF n = 0 THEN 1 ELSE 2 * g[n - 1]
           ff[n \in Nat] == Def(ff, n)
<1>1. ASSUME NEW n \in Nat, NEW g, NEW h, \A i \in 0 .. (n - 1) : g[i] = h[i]
      PROVE  Def(g, n) = Def(h, n)
    BY <1>1
<1> HIDE DEF Def
<1>2. ff = [n \in Nat |-> Def(ff, n)]
    BY <1>1, RecursiveFcnOfNat, Isa
<1> USE DEF Def
<1>3. ff = Pow2
    BY Zenon DEF Pow2
<1> HIDE DEF ff
<1> QED BY <1>2, <1>3

(**************************************************************************)
(* Every power of two is a positive natural number.                       *)
(**************************************************************************)
LEMMA Pow2Facts ==
\A i \in Nat : Pow2[i] \in Nat /\ Pow2[i] >= 1
<1> DEFINE P(n) == Pow2[n] \in Nat /\ Pow2[n] >= 1
<1>1. P(0)
    BY Pow2Def
<1>2. \A n \in Nat : P(n) => P(n + 1)
    BY Pow2Def
<1>3. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3

(**************************************************************************)
(* The powers of two increase with the exponent.                          *)
(**************************************************************************)
LEMMA Pow2Monotone ==
\A a, b \in Nat : a <= b => Pow2[a] <= Pow2[b]
<1> DEFINE P(n) == \A a \in Nat : a <= n => Pow2[a] <= Pow2[n]
<1>1. P(0)
    BY Pow2Facts
<1>2. \A n \in Nat : P(n) => P(n + 1)
    <2> SUFFICES ASSUME NEW n \in Nat, P(n), NEW a \in Nat, a <= n + 1
                 PROVE  Pow2[a] <= Pow2[n + 1]
        OBVIOUS
    <2>1. Pow2[n + 1] = 2 * Pow2[n] /\ Pow2[n] \in Nat /\ Pow2[n + 1] \in Nat /\ Pow2[a] \in Nat
        BY Pow2Def, Pow2Facts
    <2> QED BY <2>1
<1>3. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3

(**************************************************************************)
(* Every value of NextPowerOfTwo is a power of two, by strong induction:  *)
(* $p(x) = 1 = 2^0$ for $x \leq 1$, and otherwise                         *)
(* $p(x) = 2 \cdot p((x + 1) \div 2)$.                                    *)
(**************************************************************************)
LEMMA NextPowerOfTwoIsPow2 ==
\A x \in Nat : \E i \in Nat : NextPowerOfTwo[x] = Pow2[i]
<1> DEFINE P(n) == \E i \in Nat : NextPowerOfTwo[n] = Pow2[i]
<1>1. ASSUME NEW n \in Nat, \A k \in 0 .. (n - 1) : P(k)
      PROVE  P(n)
    <2>1. CASE n <= 1
        BY <2>1, NextPowerOfTwoDef, Pow2Def
    <2>2. CASE n >= 2
        <3> DEFINE u == (n + 1) \div 2
        <3>1. u \in 0 .. (n - 1)
            BY <2>2
        <3>2. PICK i \in Nat : NextPowerOfTwo[u] = Pow2[i]
            BY <1>1, <3>1
        <3>3. NextPowerOfTwo[n] = 2 * NextPowerOfTwo[u]
            BY <2>2, NextPowerOfTwoDef
        <3>4. Pow2[i + 1] = 2 * Pow2[i]
            BY Pow2Def
        <3> QED BY <3>2, <3>3, <3>4
    <2> QED BY <2>1, <2>2
<1>2. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

(**************************************************************************)
(* For $x \geq 1$, $x \leq p(x) < 2x$, by strong induction. For           *)
(* $x = 2u - 1$ with $u \geq 2$, $p(u)$ is even, so $p(u) < 2u$ gives     *)
(* $p(u) < x$ and hence $p(x) = 2 p(u) < 2x$.                             *)
(**************************************************************************)
LEMMA NextPowerOfTwoBounds ==
\A x \in Nat : x >= 1 => /\ NextPowerOfTwo[x] \in Nat
                         /\ x <= NextPowerOfTwo[x]
                         /\ NextPowerOfTwo[x] < 2 * x
<1> DEFINE P(n) == n >= 1 => /\ NextPowerOfTwo[n] \in Nat
                             /\ n <= NextPowerOfTwo[n]
                             /\ NextPowerOfTwo[n] < 2 * n
<1>1. ASSUME NEW n \in Nat, \A k \in 0 .. (n - 1) : P(k)
      PROVE  P(n)
    <2>1. CASE n = 1
        BY <2>1, NextPowerOfTwoDef
    <2>2. CASE n >= 2
        <3> DEFINE u == (n + 1) \div 2
        <3>1. u \in 0 .. (n - 1) /\ u >= 1 /\ (n = 2 * u \/ n = 2 * u - 1)
            BY <2>2
        <3>2. NextPowerOfTwo[u] \in Nat /\ u <= NextPowerOfTwo[u] /\ NextPowerOfTwo[u] < 2 * u
            BY <1>1, <3>1
        <3>3. NextPowerOfTwo[n] = 2 * NextPowerOfTwo[u]
            BY <2>2, NextPowerOfTwoDef
        <3>4. CASE n = 2 * u
            BY <3>2, <3>3, <3>4
        <3>5. CASE n = 2 * u - 1
            <4>1. u >= 2
                BY <2>2, <3>5
            <4>2. PICK k \in Nat : NextPowerOfTwo[u] = 2 * k
                <5>1. NextPowerOfTwo[u] = 2 * NextPowerOfTwo[(u + 1) \div 2]
                    BY <4>1, NextPowerOfTwoDef
                <5>2. NextPowerOfTwo[(u + 1) \div 2] \in Nat
                    BY NextPowerOfTwoInNat
                <5> QED BY <5>1, <5>2
            <4> QED BY <3>2, <3>3, <3>5, <4>2
        <3> QED BY <3>1, <3>4, <3>5
    <2> QED BY <2>1, <2>2
<1>2. \A n \in Nat : P(n)
    <2> HIDE DEF P
    <2> QED BY <1>1, GeneralNatInduction, Isa
<1> QED BY <1>2

(**************************************************************************)
(* For $d > 1$, $p((d + 1) \div 2)$ is the largest power of two less than *)
(* $d$. With $J = p((d + 1) \div 2)$, $p(d) = 2J$ and $d \leq p(d) < 2d$  *)
(* (NextPowerOfTwoBounds) give $d \leq 2J$ and $J < d$. So $J$ is a power *)
(* of two below $d$, and every power of two below $d \leq 2J$ is at most  *)
(* $J$ by Pow2Monotone.                                                   *)
(**************************************************************************)
LEMMA NextPowerOfTwoLargestBelow ==
ASSUME NEW d \in Nat, d > 1
PROVE  /\ NextPowerOfTwo[(d + 1) \div 2] \in {Pow2[i] : i \in Nat}
       /\ NextPowerOfTwo[(d + 1) \div 2] < d
       /\ \A i \in Nat : Pow2[i] < d => Pow2[i] <= NextPowerOfTwo[(d + 1) \div 2]
<1> DEFINE m == (d + 1) \div 2
<1>1. m \in Nat
    OBVIOUS
<1>2. /\ NextPowerOfTwo[m] \in Nat
      /\ NextPowerOfTwo[d] = 2 * NextPowerOfTwo[m]
      /\ d <= NextPowerOfTwo[d] /\ NextPowerOfTwo[d] < 2 * d
    <2>1. NextPowerOfTwo[d] = 2 * NextPowerOfTwo[m]
        BY <1>1, NextPowerOfTwoDef
    <2> QED BY <1>1, <2>1, NextPowerOfTwoInNat, NextPowerOfTwoBounds
<1>3. PICK k \in Nat : NextPowerOfTwo[m] = Pow2[k]
    BY <1>1, NextPowerOfTwoIsPow2
<1>4. NextPowerOfTwo[m] < d
    BY <1>2
<1>5. \A i \in Nat : Pow2[i] < d => Pow2[i] <= NextPowerOfTwo[m]
    <2> SUFFICES ASSUME NEW i \in Nat, Pow2[i] < d
                 PROVE  Pow2[i] <= Pow2[k]
        BY <1>3
    <2>1. Pow2[k + 1] = 2 * Pow2[k]
        BY Pow2Def
    <2>2. d <= Pow2[k + 1]
        BY <1>2, <1>3, <2>1
    <2>3. k + 1 <= i => Pow2[k + 1] <= Pow2[i]
        BY Pow2Monotone
    <2>4. i <= k
        BY <2>2, <2>3, Pow2Facts
    <2> QED BY <2>4, Pow2Monotone
<1> QED BY <1>3, <1>4, <1>5

(**************************************************************************)
(* The power-of-two jump of the paper equals the expression with which    *)
(* VoteNonMandatory computes it. For $d > 1$, both                        *)
(* $NextPowerOfTwo[(d + 1) \div 2]$ and the value that Jump chooses are   *)
(* largest powers of two below $d$ (NextPowerOfTwoLargestBelow), and      *)
(* two such powers are each at most the other.                            *)
(**************************************************************************)
THEOREM JumpIsNextPowerOfTwo ==
\A d \in Nat : d >= 1 => Jump(d) = NextPowerOfTwo[(d + 1) \div 2]
<1> SUFFICES ASSUME NEW d \in Nat, d >= 1
             PROVE  Jump(d) = NextPowerOfTwo[(d + 1) \div 2]
    OBVIOUS
<1>1. CASE d = 1
    BY <1>1, NextPowerOfTwoDef DEF Jump
<1>2. CASE d > 1
    <2> DEFINE S == {Pow2[i] : i \in Nat}
               Q(J) == J < d /\ \A i \in Nat : Pow2[i] < d => Pow2[i] <= J
               P == NextPowerOfTwo[(d + 1) \div 2]
    <2>1. P \in S /\ Q(P)
        BY <1>2, NextPowerOfTwoLargestBelow
    <2> DEFINE C == CHOOSE J \in S : Q(J)
    <2>2. Jump(d) = C
        BY <1>2 DEF Jump
    <2>3. \A J1, J2 \in S : Q(J1) /\ Q(J2) => J1 = J2
        BY Pow2Facts
    <2>4. C \in S /\ Q(C)
        BY <2>1
    <2> HIDE DEF S, Q, P, C, Jump
    <2>5. C = P
        BY <2>1, <2>3, <2>4
    <2> QED BY <2>2, <2>5 DEF P
<1> QED BY <1>1, <1>2
(**************************************************************************)
(* The initial state                                                      *)
(**************************************************************************)

(**************************************************************************)
(* The initial state satisfies the inductive invariant: every block has   *)
(* height 0, only genesis is finalized, every validator has voted for     *)
(* genesis, and every honest validator has genesis as its best blocks and *)
(* current mandatory block, has recorded genesis, and has no active       *)
(* round.                                                                 *)
(**************************************************************************)
THEOREM InitIndInv == Init => IndInv
<1> SUFFICES ASSUME Init
             PROVE  IndInv
    OBVIOUS
<1> USE DEF Init, Finalized, Proposed
<1>0. gen \in Blocks
    BY NonEmptyBlocks DEF gen
<1>1. TypeOK
    BY <1>0 DEF TypeOK, Heights, Epochs, VoteMessage
<1>2. NonGenesisParentExists
    BY DEF NonGenesisParentExists
<1>3. UniqueBlockHeights
    BY DEF UniqueBlockHeights
<1>4. BestBlocksFinalized
    BY <1>0 DEF BestBlocksFinalized
<1>5. ActiveRoundsBelowBestFinalized
    BY DEF ActiveRoundsBelowBestFinalized
<1>6. VotesImplyActiveRounds
    BY <1>0 DEF VotesImplyActiveRounds
<1>7. HonestVotesFinalized
    BY DEF HonestVotesFinalized, Voters
<1>8. MandatoryBlocksJustifiedUpToBestJustified
    BY QuorumAssumption DEF Voters, MandatoryBlocksJustifiedUpToBestJustified, IsMandatory, Justified
<1>9. CurrentMandatoryPointsToMandatory
    BY <1>0 DEF CurrentMandatoryPointsToMandatory, IsMandatory
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory
    BY DEF ActiveRoundsAfterJustifiedCurrentMandatory
<1>11. MandatoryEarlierBlocksRecorded
    BY <1>0 DEF MandatoryEarlierBlocksRecorded
<1>12. CurrentMandatoryJustifiedEpoch
    BY DEF CurrentMandatoryJustifiedEpoch
<1>13. MandatoryBlocksBelowBestJustified
    BY <1>0 DEF MandatoryBlocksBelowBestJustified
<1>14. ReceiveReadyCurrentMandatoryVoted
    BY DEF ReceiveReadyCurrentMandatoryVoted
<1>15. MandatoryBlocksVotedUpToBestJustified
    BY <1>0 DEF MandatoryBlocksVotedUpToBestJustified, IsMandatory, Voters, Validators
<1>16. RecordedBlocksMandatory
    BY <1>0 DEF RecordedBlocksMandatory, IsMandatory
<1>17. RecordedMandatoryBlocks /\ RecordedBlocksJustifiedAndVoted
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF TypeOK, RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17 DEF IndInv

(**************************************************************************)
(* The inductive step                                                     *)
(**************************************************************************)

(**************************************************************************)
(* Propose(b, p, e) gives the unproposed block $b$ a parent, height,      *)
(* epoch, and the status "Proposed", and finalizes no block.              *)
(* NonGenesisParentExists holds for $b$, since $p$ is a valid parent, and *)
(* for every other proposed block, whose parent is proposed and hence not *)
(* $b$. The other conjuncts besides TypeOK constrain only finalized       *)
(* blocks and the blocks that honest validators voted for, which are      *)
(* finalized (HonestVotesFinalized); none of them is $b$.                 *)
(**************************************************************************)
LEMMA ProposeStep ==
ASSUME IndInv, NEW b \in Blocks, NEW p \in Blocks, NEW e \in Epochs,
       Propose(b, p, e)
PROVE  IndInv'
<1> USE DEF IndInv, TypeOK, Heights, Epochs, Propose, propose
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1>fin. \A c \in Blocks : /\ Finalized(c)' <=> Finalized(c)
                          /\ Finalized(c) => c /= b
    BY DEF Finalized, Proposed
<1>man. \A c \in Blocks : IsMandatory(c)' <=> IsMandatory(c)
    BY <1>fin DEF IsMandatory
<1>jus. \A c \in Blocks : Justified(c)' <=> Justified(c)
    BY <1>fin DEF Justified, Voters
<1>1. TypeOK'
    OBVIOUS
<1>2. NonGenesisParentExists'
    BY <1>fin DEF NonGenesisParentExists, ValidParent, Proposed
<1>3. UniqueBlockHeights'
    BY <1>fin DEF UniqueBlockHeights
<1>4. BestBlocksFinalized'
    BY <1>fin DEF BestBlocksFinalized
<1>5. ActiveRoundsBelowBestFinalized'
    BY <1>fin DEF ActiveRoundsBelowBestFinalized, BestBlocksFinalized
<1>6. VotesImplyActiveRounds'
    BY <1>fin DEF VotesImplyActiveRounds, Voters, BestBlocksFinalized, HonestVotesFinalized
<1>7. HonestVotesFinalized'
    BY <1>fin DEF HonestVotesFinalized, Voters
<1>8. MandatoryBlocksJustifiedUpToBestJustified'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW c \in Blocks, IsMandatory(c)',
                        height'[c] <= height'[bestJustified'[u]]
                 PROVE  Justified(c)' /\ c \in mandatoryBlocks'[u]
        BY DEF MandatoryBlocksJustifiedUpToBestJustified
    <2>1. IsMandatory(c) /\ c /= b /\ bestJustified[u] /= b
        BY <1>man, <1>fin DEF IsMandatory, BestBlocksFinalized
    <2>2. height[c] <= height[bestJustified[u]]
        BY <2>1
    <2> QED BY <2>1, <2>2, <1>jus DEF MandatoryBlocksJustifiedUpToBestJustified
<1>9. CurrentMandatoryPointsToMandatory'
    BY <1>man DEF CurrentMandatoryPointsToMandatory
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY <1>fin DEF ActiveRoundsAfterJustifiedCurrentMandatory, BestBlocksFinalized, CurrentMandatoryPointsToMandatory, IsMandatory
<1>11. MandatoryEarlierBlocksRecorded'
    BY <1>fin DEF MandatoryEarlierBlocksRecorded, CurrentMandatoryPointsToMandatory, IsMandatory
<1>12. CurrentMandatoryJustifiedEpoch'
    BY <1>fin DEF CurrentMandatoryJustifiedEpoch, BestBlocksFinalized, CurrentMandatoryPointsToMandatory, IsMandatory
<1>13. MandatoryBlocksBelowBestJustified'
    BY <1>fin DEF MandatoryBlocksBelowBestJustified, BestBlocksFinalized
<1>14. ReceiveReadyCurrentMandatoryVoted'
    BY <1>fin DEF ReceiveReadyCurrentMandatoryVoted, Voters, BestBlocksFinalized, CurrentMandatoryPointsToMandatory, IsMandatory
<1>15. MandatoryBlocksVotedUpToBestJustified'
    BY <1>fin, <1>man DEF MandatoryBlocksVotedUpToBestJustified, Voters, BestBlocksFinalized, IsMandatory
<1>16. RecordedBlocksMandatory'
    BY <1>man DEF RecordedBlocksMandatory
<1>17. RecordedMandatoryBlocks' /\ RecordedBlocksJustifiedAndVoted'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17

(**************************************************************************)
(* Finalize(b) finalizes the proposed block $b$, whose parent is          *)
(* finalized and which lies above every finalized block. So the finalized *)
(* blocks keep one block per height and finalized parents, and every      *)
(* block other than $b$ is mandatory after the step iff it was before.    *)
(* The conjuncts about mandatory blocks read only blocks at or below a    *)
(* block that was finalized before the step, and these are not $b$.       *)
(**************************************************************************)
LEMMA FinalizeStep ==
ASSUME IndInv, NEW b \in Blocks, Finalize(b)
PROVE  IndInv'
<1> USE DEF IndInv, TypeOK, Heights, Epochs, Finalize
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1>fin. \A c \in Blocks : Finalized(c)' <=> Finalized(c) \/ c = b
    BY DEF Finalized
<1>man. \A c \in Blocks \ {b} : IsMandatory(c)' <=> IsMandatory(c)
    BY <1>fin DEF IsMandatory
<1>nb. \A u \in HonestValidators, c \in Blocks : height[c] <= height[bestJustified[u]] => c /= b
    BY DEF BestBlocksFinalized
<1>1. TypeOK'
    OBVIOUS
<1>2. NonGenesisParentExists'
    BY DEF Finalized, NonGenesisParentExists, ValidParent, Proposed
<1>3. UniqueBlockHeights'
    BY <1>fin DEF UniqueBlockHeights
<1>4. BestBlocksFinalized'
    BY <1>fin DEF BestBlocksFinalized
<1>5. ActiveRoundsBelowBestFinalized'
    BY DEF ActiveRoundsBelowBestFinalized
<1>6. VotesImplyActiveRounds'
    BY DEF VotesImplyActiveRounds, Voters
<1>7. HonestVotesFinalized'
    BY <1>fin DEF HonestVotesFinalized, Voters
<1>8. MandatoryBlocksJustifiedUpToBestJustified'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW c \in Blocks, IsMandatory(c)',
                        height[c] <= height[bestJustified[u]]
                 PROVE  Justified(c)' /\ c \in mandatoryBlocks[u]
        BY DEF MandatoryBlocksJustifiedUpToBestJustified
    <2>1. Justified(c) /\ c \in mandatoryBlocks[u]
        BY <1>nb, <1>man DEF MandatoryBlocksJustifiedUpToBestJustified
    <2> QED BY <2>1, <1>fin DEF Justified, Voters
<1>9. CurrentMandatoryPointsToMandatory'
    BY <1>man DEF CurrentMandatoryPointsToMandatory, IsMandatory
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY DEF ActiveRoundsAfterJustifiedCurrentMandatory
<1>11. MandatoryEarlierBlocksRecorded'
    BY <1>man DEF MandatoryEarlierBlocksRecorded, CurrentMandatoryPointsToMandatory, IsMandatory
<1>12. CurrentMandatoryJustifiedEpoch'
    BY DEF CurrentMandatoryJustifiedEpoch
<1>13. MandatoryBlocksBelowBestJustified'
    BY <1>fin DEF MandatoryBlocksBelowBestJustified
<1>14. ReceiveReadyCurrentMandatoryVoted'
    BY DEF ReceiveReadyCurrentMandatoryVoted, Voters
<1>15. MandatoryBlocksVotedUpToBestJustified'
    BY <1>nb, <1>man DEF MandatoryBlocksVotedUpToBestJustified, Voters
<1>16. RecordedBlocksMandatory'
    BY <1>nb, <1>man DEF RecordedBlocksMandatory, MandatoryBlocksBelowBestJustified
<1>17. RecordedMandatoryBlocks' /\ RecordedBlocksJustifiedAndVoted'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17

(**************************************************************************)
(* ReceiveFinalized(v, b) raises the best finalized block of $v$ to the   *)
(* higher finalized block $b$ and may advance $currentMandatory[v]$       *)
(* (UpdateCurrentMandatoryStep). Apart from moving $v$ to the "Vote"      *)
(* step, it changes no other variable.                                    *)
(**************************************************************************)
LEMMA ReceiveFinalizedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW b \in Blocks,
       ReceiveFinalized(v, b)
PROVE  IndInv'
<1> USE DEF IndInv, TypeOK, Heights, ReceiveFinalized
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1>0. Finalized(bestJustified[v]) /\ height[bestJustified[v]] <= height[bestFinalized[v]]
    BY DEF BestBlocksFinalized
<1>cm. /\ currentMandatory' \in [HonestValidators -> Blocks]
       /\ \A u \in HonestValidators \ {v} : currentMandatory'[u] = currentMandatory[u]
       /\ CurrentMandatoryPointsToMandatory'
       /\ ActiveRoundsAfterJustifiedCurrentMandatory'
       /\ MandatoryEarlierBlocksRecorded'
       /\ CurrentMandatoryJustifiedEpoch'
    BY <1>0, UpdateCurrentMandatoryStep DEF MandatoryBlocksJustifiedUpToBestJustified
<1>1. TypeOK'
    BY <1>cm
<1>2. NonGenesisParentExists'
    BY DEF NonGenesisParentExists, ValidParent, Proposed, Finalized
<1>3. UniqueBlockHeights'
    BY DEF UniqueBlockHeights, Finalized
<1>4. BestBlocksFinalized'
    BY DEF BestBlocksFinalized, Finalized
<1>5. ActiveRoundsBelowBestFinalized'
    BY DEF ActiveRoundsBelowBestFinalized
<1>6. VotesImplyActiveRounds'
    BY DEF VotesImplyActiveRounds, Voters
<1>7. HonestVotesFinalized'
    BY DEF HonestVotesFinalized, Voters, Finalized
<1>8. MandatoryBlocksJustifiedUpToBestJustified'
    BY DEF MandatoryBlocksJustifiedUpToBestJustified, IsMandatory, Justified, Voters, Finalized
<1>9. CurrentMandatoryPointsToMandatory'
    BY <1>cm
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY <1>cm
<1>11. MandatoryEarlierBlocksRecorded'
    BY <1>cm
<1>12. CurrentMandatoryJustifiedEpoch'
    BY <1>cm
<1>13. MandatoryBlocksBelowBestJustified'
    BY DEF MandatoryBlocksBelowBestJustified, Finalized
<1>14. ReceiveReadyCurrentMandatoryVoted'
    BY <1>cm DEF ReceiveReadyCurrentMandatoryVoted, Voters
<1>15. MandatoryBlocksVotedUpToBestJustified'
    BY DEF MandatoryBlocksVotedUpToBestJustified, IsMandatory, Voters, Finalized
<1>16. RecordedBlocksMandatory'
    BY DEF RecordedBlocksMandatory, IsMandatory, Finalized
<1>17. RecordedMandatoryBlocks' /\ RecordedBlocksJustifiedAndVoted'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17

(**************************************************************************)
(* ReceiveJustified(v, b) raises the best justified block of $v$ to the   *)
(* justified block $b$, which lies in the epoch of                        *)
(* $m = currentMandatory[v]$, drops the active rounds of $v$ at or below  *)
(* $height[b]$, and records $b$ if $b = m$. Every mandatory block $c$ at  *)
(* or below $b$ is then justified and recorded. If $c$ lies above         *)
(* $bestJustified[v]$, then $c = b = m$: a mandatory block below $m$ is   *)
(* recorded, hence not above $bestJustified[v]$, and if $b \neq m$, then  *)
(* $m$ is recorded, so $c$ would lie above $m$ and at or below $b$ in the *)
(* epoch of $m$ (NoMandatoryWithinEpoch). Then $currentMandatory[v]$ may  *)
(* advance (UpdateCurrentMandatoryStep).                                  *)
(**************************************************************************)
LEMMA ReceiveJustifiedStep ==
ASSUME IndInv, NEW v \in HonestValidators, NEW b \in Blocks,
       ReceiveJustified(v, b)
PROVE  IndInv'
<1> USE DEF IndInv, TypeOK, Heights, ReceiveJustified
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1> DEFINE m == currentMandatory[v]
<1>0. /\ Finalized(b) /\ Finalized(bestJustified[v]) /\ Finalized(bestFinalized[v])
      /\ epoch[b] = epoch[m]
    BY DEF Justified, BestBlocksFinalized
<1>em. EpochMonotone
    BY EpochMonotoneFromInv
<1>mb. /\ mandatoryBlocks' \in [HonestValidators -> SUBSET Blocks]
       /\ \A u \in HonestValidators \ {v} : mandatoryBlocks'[u] = mandatoryBlocks[u]
       /\ mandatoryBlocks'[v] = IF m = b THEN mandatoryBlocks[v] \cup {b} ELSE mandatoryBlocks[v]
    BY DEF updateMandatorySet
<1>jv. \A c \in Blocks : IsMandatory(c) /\ height[c] <= height[b]
                         => Justified(c) /\ c \in mandatoryBlocks'[v]
    <2> SUFFICES ASSUME NEW c \in Blocks, IsMandatory(c), height[c] <= height[b]
                 PROVE  Justified(c) /\ c \in mandatoryBlocks'[v]
        OBVIOUS
    <2>1. mandatoryBlocks[v] \subseteq mandatoryBlocks'[v]
        BY <1>mb
    <2>2. CASE height[c] <= height[bestJustified[v]]
        BY <2>1, <2>2 DEF MandatoryBlocksJustifiedUpToBestJustified
    <2>3. CASE height[bestJustified[v]] < height[c]
        <3>1. height[m] <= height[c]
            <4> SUFFICES ASSUME height[c] < height[m]
                         PROVE  FALSE
                OBVIOUS
            <4>1. c \in mandatoryBlocks[v]
                BY DEF MandatoryEarlierBlocksRecorded
            <4> QED BY <4>1, <2>3 DEF MandatoryBlocksBelowBestJustified
        <3>2. b = m
            <4> SUFFICES ASSUME b /= m
                         PROVE  FALSE
                OBVIOUS
            <4>1. m \in mandatoryBlocks[v] /\ epoch[b] = epoch[m]
                OBVIOUS
            <4>2. height[m] <= height[bestJustified[v]] /\ Finalized(m)
                BY <4>1 DEF MandatoryBlocksBelowBestJustified
            <4>3. height[m] < height[c]
                BY <4>2, <2>3
            <4> QED BY <4>1, <4>2, <4>3, <1>0, <1>em, NoMandatoryWithinEpoch
        <3>3. c = b
            BY <3>1, <3>2, <1>0 DEF UniqueBlockHeights, IsMandatory
        <3> QED BY <3>2, <3>3, <1>mb
    <2> QED BY <2>2, <2>3
<1>cm. /\ currentMandatory' \in [HonestValidators -> Blocks]
       /\ \A u \in HonestValidators \ {v} : currentMandatory'[u] = currentMandatory[u]
       /\ CurrentMandatoryPointsToMandatory'
       /\ ActiveRoundsAfterJustifiedCurrentMandatory'
       /\ MandatoryEarlierBlocksRecorded'
       /\ CurrentMandatoryJustifiedEpoch'
    BY <1>0, <1>mb, <1>jv, UpdateCurrentMandatoryStep
<1>1. TypeOK'
    BY <1>cm, <1>mb
<1>2. NonGenesisParentExists'
    BY DEF NonGenesisParentExists, ValidParent, Proposed, Finalized
<1>3. UniqueBlockHeights'
    BY DEF UniqueBlockHeights, Finalized
<1>4. BestBlocksFinalized'
    BY <1>0 DEF BestBlocksFinalized, Finalized
<1>5. ActiveRoundsBelowBestFinalized'
    BY DEF ActiveRoundsBelowBestFinalized
<1>6. VotesImplyActiveRounds'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW c \in Blocks, u \in Voters(c),
                        height[c] > height[bestJustified'[u]]
                 PROVE  height[c] \in activeRounds'[u]
        BY DEF VotesImplyActiveRounds, Voters
    <2>1. CASE u = v
        BY <2>1 DEF VotesImplyActiveRounds
    <2>2. CASE u /= v
        BY <2>2 DEF VotesImplyActiveRounds
    <2> QED BY <2>1, <2>2
<1>7. HonestVotesFinalized'
    BY DEF HonestVotesFinalized, Voters, Finalized
<1>8. MandatoryBlocksJustifiedUpToBestJustified'
    BY <1>jv, <1>mb DEF MandatoryBlocksJustifiedUpToBestJustified, IsMandatory, Justified, Voters, Finalized
<1>9. CurrentMandatoryPointsToMandatory'
    BY <1>cm
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY <1>cm
<1>11. MandatoryEarlierBlocksRecorded'
    BY <1>cm
<1>12. CurrentMandatoryJustifiedEpoch'
    BY <1>cm
<1>13. MandatoryBlocksBelowBestJustified'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW c \in mandatoryBlocks'[u]
                 PROVE  Finalized(c) /\ height[c] <= height[bestJustified'[u]]
        BY DEF MandatoryBlocksBelowBestJustified, Finalized
    <2>1. CASE u = v
        <3>1. /\ bestJustified'[v] = b
              /\ height[bestJustified[v]] < height[b]
              /\ c \in mandatoryBlocks[v] \cup {b}
            BY <2>1, <1>mb
        <3> QED BY <2>1, <3>1, <1>0 DEF MandatoryBlocksBelowBestJustified
    <2>2. CASE u /= v
        BY <2>2, <1>mb DEF MandatoryBlocksBelowBestJustified
    <2> QED BY <2>1, <2>2
<1>14. ReceiveReadyCurrentMandatoryVoted'
    BY <1>cm DEF ReceiveReadyCurrentMandatoryVoted, Voters
<1>15. MandatoryBlocksVotedUpToBestJustified'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW c \in Blocks, IsMandatory(c),
                        height[c] <= height[bestJustified'[u]]
                 PROVE  u \in Voters(c)
        BY DEF MandatoryBlocksVotedUpToBestJustified, IsMandatory, Voters, Finalized
    <2>1. CASE u /= v \/ height[c] <= height[bestJustified[v]]
        BY <2>1 DEF MandatoryBlocksVotedUpToBestJustified
    <2>2. CASE u = v /\ height[bestJustified[v]] < height[c]
        <3>1. bestJustified'[v] = b /\ height[c] <= height[b]
            BY <2>2
        <3>2. c = m
            BY <2>2, <3>1, <1>jv, <1>mb DEF MandatoryBlocksBelowBestJustified
        <3> QED BY <2>2, <3>1, <3>2 DEF ReceiveReadyCurrentMandatoryVoted
    <2> QED BY <2>1, <2>2
<1>16. RecordedBlocksMandatory'
    <2> SUFFICES ASSUME NEW u \in HonestValidators, NEW c \in mandatoryBlocks'[u]
                 PROVE  IsMandatory(c)
        BY DEF RecordedBlocksMandatory, IsMandatory, Finalized
    <2>1. c \in mandatoryBlocks[u] \/ c = m
        BY <1>mb
    <2> QED BY <2>1 DEF RecordedBlocksMandatory, CurrentMandatoryPointsToMandatory
<1>17. RecordedMandatoryBlocks'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1>18. RecordedBlocksJustifiedAndVoted'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17, <1>18

(**************************************************************************)
(* The round that VoteNonMandatory selects. The liveness proofs refer to  *)
(* it by this name.                                                       *)
(**************************************************************************)
NMRound(v) ==
    height[bestJustified[v]]
      + NextPowerOfTwo[((height[bestFinalized[v]] - height[bestJustified[v]]) + 1) \div 2]

(**************************************************************************)
(* CastVote(v) votes in a round $r$, which is the height of the current   *)
(* mandatory block of $v$ while the best justified block of $v$ lies      *)
(* below it. If $r$ is not above the best finalized block of $v$, round   *)
(* $r$ becomes active and $v$ votes for the finalized blocks at height    *)
(* $r$; otherwise only the step of $v$ changes. Votes are only added, so  *)
(* justified blocks stay justified (JustifiedStays).                      *)
(**************************************************************************)
LEMMA CastVoteStep ==
ASSUME IndInv, NEW v \in HonestValidators, CastVote(v)
PROVE  IndInv'
<1> USE DEF IndInv, TypeOK, Heights
<1>u. /\ pc' = [pc EXCEPT ![v] = "Receive"]
      /\ UNCHANGED <<bestFinalized, bestJustified, currentMandatory, mandatoryBlocks, height, status, parent, epoch>>
    BY DEF CastVote
<1>r. PICK r \in Nat : /\ castVote(v, r)
                       /\ height[bestJustified[v]] < height[currentMandatory[v]]
                          => r = height[currentMandatory[v]]
    BY NextPowerOfTwoInNat DEF VoteMandatory, BestBlocksFinalized, VoteNonMandatory, CastVote
<1> DEFINE F == height[bestFinalized[v]]
<1>ar. activeRounds' = IF r <= F
                       THEN [activeRounds EXCEPT ![v] = activeRounds[v] \cup {r}]
                       ELSE activeRounds
    BY <1>r DEF castVote
<1>vt. \A c \in Blocks, u \in Validators :
           u \in Voters(c)' <=> \/ u \in Voters(c)
                                \/ u = v /\ r <= F /\ Finalized(c) /\ height[c] = r
    BY <1>r DEF castVote, Voters
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1>1. TypeOK'
    BY <1>u, <1>r DEF castVote, VoteMessage, Validators
<1>2. NonGenesisParentExists'
    BY <1>u DEF NonGenesisParentExists, ValidParent, Proposed, Finalized
<1>3. UniqueBlockHeights'
    BY <1>u DEF UniqueBlockHeights, Finalized
<1>4. BestBlocksFinalized'
    BY <1>u DEF BestBlocksFinalized, Finalized
<1>5. ActiveRoundsBelowBestFinalized'
    BY <1>u, <1>ar DEF ActiveRoundsBelowBestFinalized
<1>6. VotesImplyActiveRounds'
    BY <1>u, <1>ar, <1>vt DEF VotesImplyActiveRounds, Validators
<1>7. HonestVotesFinalized'
    BY <1>u, <1>vt DEF HonestVotesFinalized, Finalized, Validators
<1>8. MandatoryBlocksJustifiedUpToBestJustified'
    BY <1>r, <1>u, JustifiedStays DEF castVote, MandatoryBlocksJustifiedUpToBestJustified, IsMandatory, Finalized
<1>9. CurrentMandatoryPointsToMandatory'
    BY <1>u DEF CurrentMandatoryPointsToMandatory, IsMandatory, Finalized
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY <1>u, <1>r, <1>ar DEF ActiveRoundsAfterJustifiedCurrentMandatory
<1>11. MandatoryEarlierBlocksRecorded'
    BY <1>u DEF MandatoryEarlierBlocksRecorded, IsMandatory, Finalized
<1>12. CurrentMandatoryJustifiedEpoch'
    BY <1>u DEF CurrentMandatoryJustifiedEpoch
<1>13. MandatoryBlocksBelowBestJustified'
    BY <1>u DEF MandatoryBlocksBelowBestJustified, Finalized
<1>14. ReceiveReadyCurrentMandatoryVoted'
    BY <1>u, <1>r, <1>vt DEF ReceiveReadyCurrentMandatoryVoted, CurrentMandatoryPointsToMandatory, IsMandatory, Validators
<1>15. MandatoryBlocksVotedUpToBestJustified'
    BY <1>u, <1>vt DEF MandatoryBlocksVotedUpToBestJustified, IsMandatory, Finalized, Validators
<1>16. RecordedBlocksMandatory'
    BY <1>u DEF RecordedBlocksMandatory, IsMandatory, Finalized
<1>17. RecordedMandatoryBlocks' /\ RecordedBlocksJustifiedAndVoted'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17

(**************************************************************************)
(* FaultyVote(v, b) only adds a vote of the faulty validator $v$. Honest  *)
(* validators vote for the same blocks as before, since $v$ is not        *)
(* honest (DisjointValidators), and justified blocks stay justified       *)
(* (JustifiedStays).                                                      *)
(**************************************************************************)
LEMMA FaultyVoteStep ==
ASSUME IndInv, NEW v \in FaultyValidators, NEW b \in Blocks,
       FaultyVote(v, b)
PROVE  IndInv'
<1> USE DEF IndInv, TypeOK, FaultyVote
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1>hv. \A c \in Blocks, u \in HonestValidators : u \in Voters(c)' <=> u \in Voters(c)
    BY DisjointValidators DEF Voters
<1>1. TypeOK'
    BY DEF VoteMessage, Validators
<1>2. NonGenesisParentExists'
    BY DEF NonGenesisParentExists, ValidParent, Proposed, Finalized
<1>3. UniqueBlockHeights'
    BY DEF UniqueBlockHeights, Finalized
<1>4. BestBlocksFinalized'
    BY DEF BestBlocksFinalized, Finalized
<1>5. ActiveRoundsBelowBestFinalized'
    BY DEF ActiveRoundsBelowBestFinalized
<1>6. VotesImplyActiveRounds'
    BY <1>hv DEF VotesImplyActiveRounds
<1>7. HonestVotesFinalized'
    BY <1>hv DEF HonestVotesFinalized, Finalized
<1>8. MandatoryBlocksJustifiedUpToBestJustified'
    BY JustifiedStays DEF MandatoryBlocksJustifiedUpToBestJustified, IsMandatory, Finalized
<1>9. CurrentMandatoryPointsToMandatory'
    BY DEF CurrentMandatoryPointsToMandatory, IsMandatory, Finalized
<1>10. ActiveRoundsAfterJustifiedCurrentMandatory'
    BY DEF ActiveRoundsAfterJustifiedCurrentMandatory
<1>11. MandatoryEarlierBlocksRecorded'
    BY DEF MandatoryEarlierBlocksRecorded, IsMandatory, Finalized
<1>12. CurrentMandatoryJustifiedEpoch'
    BY DEF CurrentMandatoryJustifiedEpoch
<1>13. MandatoryBlocksBelowBestJustified'
    BY DEF MandatoryBlocksBelowBestJustified, Finalized
<1>14. ReceiveReadyCurrentMandatoryVoted'
    BY <1>hv DEF ReceiveReadyCurrentMandatoryVoted
<1>15. MandatoryBlocksVotedUpToBestJustified'
    BY <1>hv DEF MandatoryBlocksVotedUpToBestJustified, IsMandatory, Finalized
<1>16. RecordedBlocksMandatory'
    BY DEF RecordedBlocksMandatory, IsMandatory, Finalized
<1>17. RecordedMandatoryBlocks' /\ RecordedBlocksJustifiedAndVoted'
    BY <1>1, <1>8, <1>13, <1>15, <1>16 DEF RecordedMandatoryBlocks, RecordedBlocksJustifiedAndVoted, MandatoryBlocksJustifiedUpToBestJustified, MandatoryBlocksBelowBestJustified, MandatoryBlocksVotedUpToBestJustified, RecordedBlocksMandatory
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>10, <1>11, <1>12, <1>14, <1>17

(**************************************************************************)
(* A step that changes no variable preserves the invariant: with all      *)
(* definitions expanded, IndInv' is IndInv.                               *)
(**************************************************************************)
LEMMA StutterStep ==
ASSUME IndInv, UNCHANGED vars
PROVE  IndInv'
BY DEF vars, IndInv, TypeOK, NonGenesisParentExists, ValidParent, Proposed, Finalized, UniqueBlockHeights, BestBlocksFinalized, ActiveRoundsBelowBestFinalized, VotesImplyActiveRounds, Voters, HonestVotesFinalized, RecordedMandatoryBlocks, IsMandatory, Justified, CurrentMandatoryPointsToMandatory, ActiveRoundsAfterJustifiedCurrentMandatory, MandatoryEarlierBlocksRecorded, CurrentMandatoryJustifiedEpoch, RecordedBlocksJustifiedAndVoted, ReceiveReadyCurrentMandatoryVoted

(**************************************************************************)
(* Every step of Next, and every stuttering step, preserves IndInv.       *)
(**************************************************************************)
THEOREM IndInvStep == IndInv /\ [Next]_vars => IndInv'
<1> SUFFICES ASSUME IndInv, [Next]_vars
             PROVE  IndInv'
    OBVIOUS
<1>1. CASE \E b, p \in Blocks : \E e \in Epochs : Propose(b, p, e)
    BY <1>1, ProposeStep
<1>2. CASE \E b \in Blocks : Finalize(b)
    BY <1>2, FinalizeStep
<1>3. CASE \E v \in HonestValidators, b \in Blocks : ReceiveFinalized(v, b)
    BY <1>3, ReceiveFinalizedStep
<1>4. CASE \E v \in HonestValidators, b \in Blocks : ReceiveJustified(v, b)
    BY <1>4, ReceiveJustifiedStep
<1>5. CASE \E v \in HonestValidators : CastVote(v)
    BY <1>5, CastVoteStep
<1>6. CASE \E v \in FaultyValidators, b \in Blocks : FaultyVote(v, b)
    BY <1>6, FaultyVoteStep
<1>7. CASE UNCHANGED vars
    BY <1>7, StutterStep
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Next, Environment, System, CorrectStep, FaultyStep

(**************************************************************************)
(* IndInv holds in every state of every behavior of Spec.                 *)
(**************************************************************************)
THEOREM IndInvTheorem == Spec => []IndInv
BY InitIndInv, IndInvStep, PTL DEF Spec

(**************************************************************************)
(* Safety                                                                 *)
(**************************************************************************)

(**************************************************************************)
(* A block whose voters form a quorum is finalized: the quorum contains   *)
(* an honest validator (QuorumAssumption), and honest validators vote     *)
(* only for finalized blocks (HonestVotesFinalized). Justified(b)         *)
(* requires $b$ to be finalized, so this shows that the requirement loses *)
(* nothing.                                                               *)
(**************************************************************************)
LEMMA QuorumIsFinalized ==
ASSUME HonestVotesFinalized, NEW b \in Blocks, Voters(b) \in Quorums
PROVE  Finalized(b)
BY QuorumAssumption DEF HonestVotesFinalized

(**************************************************************************)
(* Every block whose voters form a quorum is finalized, in every state of *)
(* every behavior of Spec.                                                *)
(**************************************************************************)
THEOREM QuorumFinalizedTheorem == Spec => []QuorumFinalized
<1>1. IndInv => QuorumFinalized
    BY QuorumIsFinalized DEF IndInv, QuorumFinalized
<1> QED BY <1>1, IndInvTheorem, PTL

(**************************************************************************)
(* No two distinct justified blocks have the same height, in every state  *)
(* of every behavior of Spec.                                             *)
(**************************************************************************)
THEOREM JustifiedAgreementTheorem == Spec => []JustifiedAgreement
<1>1. IndInv => JustifiedAgreement
    BY DEF IndInv, JustifiedAgreement, Justified, UniqueBlockHeights
<1> QED BY <1>1, IndInvTheorem, PTL

(**************************************************************************)
(* The finalized blocks form a single chain, in every state of every      *)
(* behavior of Spec: every finalized block of positive height has a       *)
(* finalized parent one height below it (NonGenesisParentExists), and no  *)
(* two distinct finalized blocks share a height (UniqueBlockHeights).     *)
(**************************************************************************)
THEOREM FinalizedChainTheorem == Spec => []FinalizedChain
<1>1. IndInv => FinalizedChain
    BY DEF IndInv, TypeOK, Heights, FinalizedChain, NonGenesisParentExists, ValidParent, Finalized, Proposed, UniqueBlockHeights
<1> QED BY <1>1, IndInvTheorem, PTL

(**************************************************************************)
(* A mandatory block $c$ below an active round $r$ of an honest validator *)
(* $v$ is recorded by $v$. If $c$ is not above $bestJustified[v]$, this   *)
(* is MandatoryBlocksJustifiedUpToBestJustified. Otherwise, let           *)
(* $m = currentMandatory[v]$. If $bestJustified[v]$ lies below $m$, then  *)
(* $r$ is at most $height[m]$                                             *)
(* (ActiveRoundsAfterJustifiedCurrentMandatory), so $c$ lies below $m$    *)
(* and is recorded (MandatoryEarlierBlocksRecorded). If not, $c$ would    *)
(* lie above $m$ and at or below $bestFinalized[v]$, which lies in the    *)
(* epoch of $m$ (CurrentMandatoryJustifiedEpoch), and                     *)
(* NoMandatoryWithinEpoch excludes this.                                  *)
(**************************************************************************)
LEMMA MandatoryBelowRoundsFromInv == IndInv => MandatoryBelowRounds
<1> SUFFICES ASSUME IndInv, NEW v \in HonestValidators, NEW r \in activeRounds[v],
                    NEW c \in Blocks, IsMandatory(c), height[c] < r
             PROVE  c \in mandatoryBlocks[v]
    BY DEF MandatoryBelowRounds
<1> DEFINE m == currentMandatory[v]
           j == bestJustified[v]
           f == bestFinalized[v]
<1> USE DEF IndInv
<1>1. /\ {m, j, f} \subseteq Blocks
      /\ {height[c], height[m], height[j], height[f], r} \subseteq Nat
    BY DEF TypeOK, Heights
<1>2. CASE height[c] <= height[j]
    BY <1>2, RecordedMandatoryFacts DEF MandatoryBlocksJustifiedUpToBestJustified
<1>3. CASE height[j] < height[m]
    <2>1. height[c] < height[m]
        BY <1>1, <1>3 DEF ActiveRoundsAfterJustifiedCurrentMandatory
    <2> QED BY <2>1 DEF MandatoryEarlierBlocksRecorded
<1>4. CASE height[j] < height[c] /\ height[m] <= height[j]
    <2>1. EpochMonotone
        BY EpochMonotoneFromInv
    <2>2. /\ Finalized(m)
          /\ Finalized(f)
          /\ epoch[m] = epoch[f]
        BY <1>4 DEF CurrentMandatoryPointsToMandatory, IsMandatory, BestBlocksFinalized, CurrentMandatoryJustifiedEpoch
    <2>3. height[m] < height[c] /\ height[c] <= height[f]
        BY <1>1, <1>4 DEF ActiveRoundsBelowBestFinalized
    <2> QED BY <1>1, <2>1, <2>2, <2>3, NoMandatoryWithinEpoch
<1> QED BY <1>1, <1>2, <1>3, <1>4

(**************************************************************************)
(* Every mandatory block below an active round of an honest validator is  *)
(* recorded by it, in every state of every behavior of Spec.              *)
(**************************************************************************)
THEOREM MandatoryBelowRoundsTheorem == Spec => []MandatoryBelowRounds
BY MandatoryBelowRoundsFromInv, IndInvTheorem, PTL

(**************************************************************************)
(* Every mandatory block $c$ at or below a justified block $b$ is         *)
(* justified. By quorum intersection, some honest validator $v$ voted for *)
(* $b$. If $c$ is not above $bestJustified[v]$, it is justified           *)
(* (MandatoryBlocksJustifiedUpToBestJustified). Otherwise $height[b]$ is  *)
(* an active round of $v$ (VotesImplyActiveRounds), so $c$ is $b$         *)
(* (UniqueBlockHeights) or lies below that round. In the latter case $v$  *)
(* has recorded $c$ (MandatoryBelowRoundsFromInv), which puts $c$ at or   *)
(* below $bestJustified[v]$ (MandatoryBlocksBelowBestJustified), a        *)
(* contradiction.                                                         *)
(**************************************************************************)
LEMMA MandatoryInOrderFromInv == IndInv => MandatoryInOrder
<1> SUFFICES ASSUME IndInv, NEW b \in Blocks, Justified(b),
                    NEW c \in Blocks, IsMandatory(c), height[c] <= height[b]
             PROVE  Justified(c)
    BY DEF MandatoryInOrder
<1> USE DEF IndInv, TypeOK, Heights
<1>rf. /\ MandatoryBlocksJustifiedUpToBestJustified
       /\ MandatoryBlocksBelowBestJustified
       /\ MandatoryBlocksVotedUpToBestJustified
       /\ RecordedBlocksMandatory
    BY RecordedMandatoryFacts
<1> USE <1>rf
<1>1. PICK v \in HonestValidators : v \in Voters(b)
    BY QuorumAssumption DEF Justified
<1>2. CASE height[c] <= height[bestJustified[v]]
    BY <1>2 DEF MandatoryBlocksJustifiedUpToBestJustified
<1>3. CASE height[bestJustified[v]] < height[c]
    BY <1>1, <1>3, MandatoryBelowRoundsFromInv DEF VotesImplyActiveRounds, MandatoryBelowRounds, MandatoryBlocksBelowBestJustified, UniqueBlockHeights, Justified, IsMandatory
<1> QED BY <1>2, <1>3

(**************************************************************************)
(* Every mandatory block at or below a justified block is justified, in   *)
(* every state of every behavior of Spec.                                 *)
(**************************************************************************)
THEOREM MandatoryInOrderTheorem == Spec => []MandatoryInOrder
BY MandatoryInOrderFromInv, IndInvTheorem, PTL

(**************************************************************************)
(* Safe, the conjunction of the five safety properties, holds in every    *)
(* state of every behavior of Spec.                                       *)
(**************************************************************************)
THEOREM SafetyTheorem == Spec => []Safe
BY QuorumFinalizedTheorem, JustifiedAgreementTheorem, FinalizedChainTheorem, MandatoryBelowRoundsTheorem, MandatoryInOrderTheorem, PTL DEF Safe

=============================================================================