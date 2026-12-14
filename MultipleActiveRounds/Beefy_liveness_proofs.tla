--------------------- MODULE Beefy_liveness_proofs --------------------------
(**************************************************************************)
(* Liveness of BEEFY, in two parts.                                       *)
(*                                                                        *)
(* Mandatory blocks: every mandatory block is eventually justified        *)
(* (MandatoryJustifiedTheorem) and recorded by every honest validator     *)
(* (MandatoryAcceptedTheorem). Both follow from CatchUpInduction: once    *)
(* a block of height $k$ is finalized, every honest validator eventually  *)
(* records every mandatory block of height at most $k$.                   *)
(*                                                                        *)
(* The environment: the finality layer never stalls while a block can be  *)
(* finalized (FinalizationProgressTheorem). This theorem uses the weak    *)
(* fairness of Finalize in L, which the liveness proofs of mandatory      *)
(* blocks do not need. The only finiteness assumption of the module is    *)
(* HonestValidatorsFinite, in the two inductions over the finite subsets  *)
(* of the honest validators; the set of blocks may be infinite.           *)
(*                                                                        *)
(* The lemmas are proved under LSpec and lifted to Spec with              *)
(* SpecImpliesLSpec.                                                      *)
(*                                                                        *)
(* Uses from Beefy_proofs:                                                *)
(*   - EpochMonotoneFromInv                                               *)
(*   - FinalizedChainCompleteFromInv                                      *)
(*   - IndInvStep                                                         *)
(*   - IndInvTheorem                                                      *)
(*   - JustifiedStays                                                     *)
(*   - NoMandatoryWithinEpoch                                             *)
(*   - RecordedMandatoryFacts                                             *)
(**************************************************************************)
EXTENDS Beefy_proofs

(**************************************************************************)
(* Liveness property: every mandatory block is eventually justified.      *)
(**************************************************************************)
MandatoryJustified ==
    \A b \in Blocks : IsMandatory(b) ~> Justified(b)

(**************************************************************************)
(* Liveness property: every justified mandatory block is eventually       *)
(* received by every honest validator.                                    *)
(**************************************************************************)
MandatoryAccepted ==
    \A b \in Blocks : IsMandatory(b) /\ Justified(b)
        ~> \A v \in HonestValidators : b \in mandatoryBlocks[v]

(**************************************************************************)
(* LSpec packages the temporal assumptions used by the liveness lemmas.   *)
(**************************************************************************)
LSpec ==
    /\ []IndInv
    /\ [][Next]_vars
    /\ L

(**************************************************************************)
(* Spec implies LSpec: []IndInv is IndInvTheorem, and the other conjuncts *)
(* of LSpec are conjuncts of Spec.                                        *)
(**************************************************************************)
LEMMA SpecImpliesLSpec == Spec => LSpec
BY IndInvTheorem, PTL DEF Spec, LSpec

(**************************************************************************)
(* Some block at height $k$ is finalized.                                 *)
(**************************************************************************)
FinalizedAtHeight(k) ==
    \E c \in Blocks : Finalized(c) /\ height[c] = k

(**************************************************************************)
(* Every honest validator has recorded every mandatory block of height at *)
(* most $h$. CaughtUp(height[b] - 1) asserts this for the mandatory       *)
(* blocks below block $b$.                                                *)
(**************************************************************************)
CaughtUp(h) ==
    \A v \in HonestValidators : \A c \in Blocks :
        IsMandatory(c) /\ height[c] <= h => c \in mandatoryBlocks[v]

(**************************************************************************)
(* Steps                                                                  *)
(**************************************************************************)

(**************************************************************************)
(* What a step of $[Next]_vars$ preserves: no vote is removed; a          *)
(* proposed block stays proposed and keeps its height and parent; a       *)
(* finalized block stays finalized and keeps its height and epoch; a      *)
(* block finalized by the step lies above every block finalized before    *)
(* it; no honest validator removes a recorded block; and the heights of   *)
(* the best finalized and best justified blocks of an honest validator    *)
(* do not decrease, and one of them increases if the validator leaves     *)
(* the "Receive" step. The stability facts of this module follow from     *)
(* these facts, without another case analysis over the actions.           *)
(**************************************************************************)
LEMMA StepFrame ==
ASSUME IndInv, [Next]_vars
PROVE  /\ votes \subseteq votes'
       /\ \A c \in Blocks : Proposed(c) => Proposed(c)' /\ height'[c] = height[c] /\ parent'[c] = parent[c]
       /\ \A c \in Blocks : Finalized(c) => Finalized(c)' /\ height'[c] = height[c] /\ epoch'[c] = epoch[c]
       /\ \A c, d \in Blocks : Finalized(c)' /\ ~Finalized(c) /\ Finalized(d) => height[d] < height'[c]
       /\ \A v \in HonestValidators : mandatoryBlocks[v] \subseteq mandatoryBlocks'[v]
       /\ \A v \in HonestValidators : height[bestFinalized[v]] <= height'[bestFinalized'[v]]
       /\ \A v \in HonestValidators : height[bestJustified[v]] <= height'[bestJustified'[v]]
       /\ \A v \in HonestValidators :
              pc[v] = "Receive" /\ pc'[v] /= "Receive"
                  => \/ height[bestFinalized[v]] < height'[bestFinalized'[v]]
                     \/ height[bestJustified[v]] < height'[bestJustified'[v]]
BY DEF IndInv, TypeOK, Heights, Finalized, Proposed, Propose, propose, BestBlocksFinalized, Finalize, ReceiveFinalized, ReceiveJustified, updateMandatorySet, CastVote, VoteMandatory, VoteNonMandatory, castVote, FaultyVote, vars, Next, Environment, System, CorrectStep, FaultyStep

(**************************************************************************)
(* A step of $[Next]_vars$ keeps a justified block justified and a        *)
(* mandatory block mandatory, and, for a finalized block $b$, it keeps    *)
(* CaughtUp(height[b] - 1). A justified block keeps its voters, and every *)
(* set of validators that contains a quorum is a quorum. A finalized      *)
(* block $c$ is mandatory after the step iff it was before: the finalized *)
(* blocks keep their heights and epochs, and a block finalized by the     *)
(* step lies above $c$. For the same reason, a block that is mandatory    *)
(* after the step and lies below $b$ was finalized, and hence mandatory,  *)
(* before it.                                                             *)
(**************************************************************************)
LEMMA StableStep ==
ASSUME IndInv, [Next]_vars, NEW b \in Blocks
PROVE  /\ Justified(b) => Justified(b)'
       /\ IsMandatory(b) => IsMandatory(b)'
       /\ Finalized(b) /\ CaughtUp(height[b] - 1) => CaughtUp(height[b] - 1)'
<1> USE DEF IndInv, TypeOK, Heights, Epochs
<1>t. TypeOK'
    BY IndInvStep
<1>1. Justified(b) => Justified(b)'
    BY StepFrame, JustifiedStays DEF Justified
<1>2. ASSUME NEW c \in Blocks, Finalized(c)
      PROVE  IsMandatory(c) <=> IsMandatory(c)'
    BY <1>2, StepFrame DEF IsMandatory
<1>3. Finalized(b) /\ CaughtUp(height[b] - 1) => CaughtUp(height[b] - 1)'
    <2> SUFFICES ASSUME Finalized(b), CaughtUp(height[b] - 1), NEW v \in HonestValidators, NEW c \in Blocks,
                        IsMandatory(c)', height'[c] <= height'[b] - 1
                 PROVE  c \in mandatoryBlocks'[v]
        BY DEF CaughtUp
    <2>1. height'[b] = height[b] /\ (~Finalized(c) => height[b] < height'[c])
        BY StepFrame DEF IsMandatory
    <2>2. Finalized(c)
        BY <2>1, <1>t
    <2> QED BY <2>2, <1>2, StepFrame DEF CaughtUp
<1> QED BY <1>1, <1>2, <1>3 DEF IsMandatory

(**************************************************************************)
(* The session start of a validator                                       *)
(**************************************************************************)

(**************************************************************************)
(* If every honest validator has recorded the mandatory blocks below the  *)
(* mandatory block $b$, and $v$ has received $b$ as finalized, then $b$   *)
(* is the current mandatory block $m$ of $v$, unless the best justified   *)
(* block of $v$ has reached $b$. If $m$ lay below $b$, then $v$ would     *)
(* have recorded $m$, so the best finalized block of $v$ would lie in the *)
(* epoch of $m$ (CurrentMandatoryJustifiedEpoch), with the mandatory      *)
(* block $b$ above $m$ and at or below it (NoMandatoryWithinEpoch). If    *)
(* $m$ lies above $b$, then $v$ has recorded $b$                          *)
(* (MandatoryEarlierBlocksRecorded), so its best justified block has      *)
(* reached $b$.                                                           *)
(**************************************************************************)
LEMMA CurrentMandatoryReaches ==
ASSUME IndInv, NEW v \in HonestValidators, NEW b \in Blocks,
       IsMandatory(b), CaughtUp(height[b] - 1), height[b] <= height[bestFinalized[v]]
PROVE  currentMandatory[v] = b \/ height[b] <= height[bestJustified[v]]
<1> DEFINE m == currentMandatory[v]
<1>t. /\ m \in Blocks /\ bestJustified[v] \in Blocks /\ bestFinalized[v] \in Blocks
      /\ height[m] \in Nat /\ height[b] \in Nat /\ height[bestJustified[v]] \in Nat /\ height[bestFinalized[v]] \in Nat
    BY DEF IndInv, TypeOK, Heights
<1>rf. MandatoryBlocksBelowBestJustified
    BY RecordedMandatoryFacts
<1>em. EpochMonotone
    BY EpochMonotoneFromInv DEF IndInv
<1>m. IsMandatory(m) /\ Finalized(m) /\ Finalized(b) /\ Finalized(bestFinalized[v])
    BY DEF IndInv, CurrentMandatoryPointsToMandatory, IsMandatory, BestBlocksFinalized
<1> SUFFICES ASSUME m /= b, height[bestJustified[v]] < height[b]
             PROVE  FALSE
    BY <1>t
<1>1. CASE height[m] < height[b]
    <2>1. m \in mandatoryBlocks[v]
        BY <1>1, <1>m, <1>t DEF CaughtUp
    <2>2. height[m] <= height[bestJustified[v]]
        BY <2>1, <1>rf DEF MandatoryBlocksBelowBestJustified
    <2>3. epoch[bestFinalized[v]] = epoch[m]
        BY <2>2 DEF IndInv, CurrentMandatoryJustifiedEpoch
    <2> QED BY <1>1, <1>m, <1>t, <1>em, <2>3, NoMandatoryWithinEpoch DEF IndInv
<1>2. CASE height[m] = height[b]
    BY <1>2, <1>m, <1>t DEF IndInv, UniqueBlockHeights
<1>3. CASE height[b] < height[m]
    <2>1. b \in mandatoryBlocks[v]
        BY <1>3 DEF IndInv, MandatoryEarlierBlocksRecorded
    <2> QED BY <2>1, <1>rf, <1>t DEF MandatoryBlocksBelowBestJustified
<1> QED BY <1>1, <1>2, <1>3, <1>t

(**************************************************************************)
(* Enabled actions                                                        *)
(**************************************************************************)

(**************************************************************************)
(* CastVote(v) is enabled whenever $v$ is at the "Vote" step: it has no   *)
(* other enabling condition, and it changes $pc[v]$.                      *)
(**************************************************************************)
LEMMA EnabledCastVote ==
ASSUME TypeOK, NEW v \in HonestValidators, pc[v] = "Vote"
PROVE  ENABLED <<CastVote(v)>>_vars
<1> USE DEF TypeOK, Heights
<1> DEFINE r == IF height[bestJustified[v]] < height[currentMandatory[v]]
                THEN height[currentMandatory[v]]
                ELSE NMRound(v)
           B == /\ pc' = [pc EXCEPT ![v] = "Receive"]
                /\ activeRounds' = IF r <= height[bestFinalized[v]]
                                   THEN [activeRounds EXCEPT ![v] = @ \cup {r}]
                                   ELSE activeRounds
                /\ votes' = IF r <= height[bestFinalized[v]]
                            THEN votes \cup {[validator |-> v, block |-> b] :
                                                b \in {c \in Blocks : Finalized(c) /\ height[c] = r}}
                            ELSE votes
                /\ UNCHANGED <<bestFinalized, bestJustified, currentMandatory, mandatoryBlocks, height, status, parent, epoch>>
<1>1. B => CastVote(v)
    BY DEF CastVote, VoteMandatory, VoteNonMandatory, castVote, NMRound
<1>2. ENABLED <<B>>_vars
    BY ExpandENABLED DEF vars
<1>3. ENABLED <<B>>_vars => ENABLED <<CastVote(v)>>_vars
    BY <1>1, ENABLEDrules
<1> QED BY <1>2, <1>3

(**************************************************************************)
(* Progress of a validator                                                *)
(**************************************************************************)

(**************************************************************************)
(* An honest validator $v$ is at the "Receive" step infinitely often: if  *)
(* it stayed at the "Vote" step, CastVote(v) would stay enabled           *)
(* (EnabledCastVote), and its weak fairness would force a CastVote(v)     *)
(* step, which returns $v$ to the "Receive" step. The receive actions of  *)
(* $v$ are enabled only at the "Receive" step, so their fairness          *)
(* conditions need this recurrence.                                       *)
(**************************************************************************)
LEMMA PCInfReceive ==
ASSUME NEW v, v \in HonestValidators
PROVE  LSpec => []<>(pc[v] = "Receive")
<1>1. IndInv => pc[v] = "Receive" \/ pc[v] = "Vote"
    BY DEF IndInv, TypeOK
<1>2. IndInv /\ pc[v] = "Vote" => ENABLED <<CastVote(v)>>_vars
    BY EnabledCastVote DEF IndInv
<1>3. IndInv /\ <<CastVote(v)>>_vars => (pc[v] = "Receive")'
    BY DEF CastVote, IndInv, TypeOK
<1>4. LSpec => WF_vars(CastVote(v))
    BY Isa DEF LSpec, L
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF LSpec

(**************************************************************************)
(* The best finalized block of an honest validator $v$ eventually reaches *)
(* every finalized block $b$. Let $S$ be the sum of the heights of the    *)
(* best finalized and best justified blocks of $v$. No step decreases     *)
(* $S$, and every step that takes $v$ from the "Receive" step increases   *)
(* it (StepFrame). While $v$ has not reached $b$, $S$ is less than twice  *)
(* the height of $b$, since the best justified block lies at or below     *)
(* the best finalized block. The proof is by induction on how far $S$     *)
(* lies below twice the height of $b$. While $S$ does not change, $v$     *)
(* eventually reaches the "Receive" step (PCInfReceive) and then stays    *)
(* there with ReceiveFinalized(v, b) enabled, so weak fairness forces     *)
(* that step, unless $S$ grows or $v$ reaches $b$ first.                  *)
(**************************************************************************)
LEMMA BestFinalizedCatchUp ==
ASSUME NEW b, b \in Blocks, NEW v, v \in HonestValidators
PROVE  LSpec => (Finalized(b) ~> height[bestFinalized[v]] >= height[b])
<1> DEFINE G == height[bestFinalized[v]] >= height[b]
           S == height[bestFinalized[v]] + height[bestJustified[v]]
           A(k) == Finalized(b) /\ S + k >= 2 * height[b]
           Reach(k) == LSpec => (A(k) ~> G)
<1>s. ASSUME NEW k, k \in Nat
      PROVE  LSpec => (A(k + 1) ~> A(k) \/ G)
    <2> USE <1>s
    <2> DEFINE P == Finalized(b) /\ ~G /\ S + k + 1 = 2 * height[b]
               R == P /\ pc[v] = "Receive"
               Q == A(k) \/ G
    <2>1. IndInv /\ A(k + 1) => P \/ Q
        BY DEF IndInv, TypeOK, Heights
    <2>f. ASSUME IndInv, [Next]_vars, Finalized(b)
          PROVE  /\ Finalized(b)' /\ height'[b] = height[b]
                 /\ height[bestFinalized[v]] <= height'[bestFinalized'[v]]
                 /\ height[bestJustified[v]] <= height'[bestJustified'[v]]
                 /\ pc[v] = "Receive" /\ pc'[v] /= "Receive" => S < S'
                 /\ height[b] \in Nat /\ height[bestFinalized[v]] \in Nat /\ height[bestJustified[v]] \in Nat
                 /\ height'[bestFinalized'[v]] \in Nat /\ height'[bestJustified'[v]] \in Nat
        <3>1. /\ height[bestFinalized[v]] \in Nat /\ height[bestJustified[v]] \in Nat /\ height[b] \in Nat
              /\ height'[bestFinalized'[v]] \in Nat /\ height'[bestJustified'[v]] \in Nat
            BY <2>f, IndInvStep DEF IndInv, TypeOK, Heights
        <3>2. /\ Finalized(b)' /\ height'[b] = height[b]
              /\ height[bestFinalized[v]] <= height'[bestFinalized'[v]]
              /\ height[bestJustified[v]] <= height'[bestJustified'[v]]
              /\ pc[v] = "Receive" /\ pc'[v] /= "Receive"
                 => \/ height[bestFinalized[v]] < height'[bestFinalized'[v]]
                    \/ height[bestJustified[v]] < height'[bestJustified'[v]]
            BY <2>f, StepFrame
        <3> QED BY <3>1, <3>2
    <2>2. IndInv /\ P /\ [Next]_vars => P' \/ Q'
        BY <2>f
    <2>3. IndInv /\ R /\ [Next]_vars => R' \/ Q'
        BY <2>f
    <2>4. IndInv /\ R /\ <<ReceiveFinalized(v, b)>>_vars => Q'
        BY DEF ReceiveFinalized, IndInv, TypeOK, Heights
    <2>5. IndInv /\ R => ENABLED <<ReceiveFinalized(v, b)>>_vars
        BY ExpandENABLED DEF ReceiveFinalized, updateCurrentMandatory, IndInv, TypeOK, Heights, vars
    <2>6. LSpec => WF_vars(ReceiveFinalized(v, b))
        BY Isa DEF LSpec, L
    <2>7. LSpec => []<>(pc[v] = "Receive")
        BY PCInfReceive
    <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, PTL DEF LSpec
<1>1. Reach(0)
    <2>1. IndInv /\ A(0) => G
        BY DEF IndInv, TypeOK, Heights, BestBlocksFinalized
    <2> QED BY <2>1, PTL DEF Reach, LSpec
<1>2. ASSUME NEW k \in Nat, Reach(k)
      PROVE  Reach(k + 1)
    <2>1. LSpec => (A(k + 1) ~> A(k) \/ G)
        BY <1>s
    <2> QED BY <1>2, <2>1, PTL DEF Reach
<1> HIDE DEF Reach
<1>3. \A k \in Nat : Reach(k)
    BY <1>1, <1>2, NatInduction, Isa
<1>4. LSpec => \A k \in Nat : [](A(k) => <>G)
    <2> SUFFICES ASSUME NEW k \in Nat
                 PROVE  LSpec => [](A(k) => <>G)
        OBVIOUS
    <2>1. Reach(k)
        BY <1>3
    <2> QED BY <2>1, PTL DEF Reach
<1>5. (\A k \in Nat : [](A(k) => <>G)) <=> [](\A k \in Nat : A(k) => <>G)
    OBVIOUS
<1>6. IndInv /\ Finalized(b) => 2 * height[b] \in Nat /\ A(2 * height[b])
    BY DEF IndInv, TypeOK, Heights
<1> HIDE DEF A
<1>7. IndInv /\ (\A k \in Nat : A(k) => <>G) => (Finalized(b) => <>G)
    BY <1>6
<1> QED BY <1>4, <1>5, <1>7, PTL DEF LSpec

(**************************************************************************)
(* If the honest validators have recorded the mandatory blocks below the  *)
(* mandatory block $b$, then an honest validator $v$ eventually votes for *)
(* $b$. The best finalized block of $v$ reaches $b$                       *)
(* (BestFinalizedCatchUp), and from then on, whenever $v$ is at the       *)
(* "Receive" step, which is infinitely often (PCInfReceive), either its   *)
(* best justified block has reached $b$, so that $v$ has voted for $b$    *)
(* (MandatoryBlocksVotedUpToBestJustified), or $b$ is its current         *)
(* mandatory block (CurrentMandatoryReaches), for which it has voted      *)
(* (ReceiveReadyCurrentMandatoryVoted).                                   *)
(**************************************************************************)
LEMMA QuorumNodeProgress ==
ASSUME NEW b, b \in Blocks, NEW v, v \in HonestValidators
PROVE  LSpec => (IsMandatory(b) /\ CaughtUp(height[b] - 1) ~> v \in Voters(b))
<1> DEFINE E == IsMandatory(b) /\ CaughtUp(height[b] - 1)
           G == height[bestFinalized[v]] >= height[b]
<1>1. E => Finalized(b)
    BY DEF IsMandatory
<1>2. IndInv /\ E /\ [Next]_vars => E'
    BY StableStep DEF IsMandatory
<1>3. IndInv /\ E /\ G /\ [Next]_vars => G'
    BY StepFrame, IndInvStep DEF IsMandatory, IndInv, TypeOK, Heights
<1>4. IndInv /\ E /\ G /\ pc[v] = "Receive" => v \in Voters(b)
    BY RecordedMandatoryFacts, CurrentMandatoryReaches DEF IndInv, TypeOK, Heights, MandatoryBlocksVotedUpToBestJustified, ReceiveReadyCurrentMandatoryVoted
<1>5. LSpec => (Finalized(b) ~> G)
    BY BestFinalizedCatchUp
<1>6. LSpec => []<>(pc[v] = "Receive")
    BY PCInfReceive
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, PTL DEF LSpec

(**************************************************************************)
(* If the honest validators have recorded the mandatory blocks below the  *)
(* mandatory block $b$, then $b$ is eventually justified. Each honest     *)
(* validator eventually votes for $b$ (QuorumNodeProgress), and votes are *)
(* never removed. By induction over the finite subsets of                 *)
(* HonestValidators, eventually all honest validators have voted for $b$. *)
(* The honest validators form a quorum, and a block with an honest voter  *)
(* is finalized (HonestVotesFinalized).                                   *)
(**************************************************************************)
LEMMA QuorumOnB ==
ASSUME NEW b, b \in Blocks
PROVE  LSpec => (IsMandatory(b) /\ CaughtUp(height[b] - 1) ~> Justified(b))
<1> DEFINE E == IsMandatory(b) /\ CaughtUp(height[b] - 1)
           T(v) == v \in Voters(b)
           W(S) == \A v \in S : T(v)
           Lift(S) == LSpec => (E ~> W(S))
<1>ext. ASSUME NEW S, S \in SUBSET HonestValidators, NEW v, v \in HonestValidators
        PROVE  LSpec => /\ [](W(S) /\ T(v) <=> W(S \cup {v}))
                        /\ [](W(S) => []W(S))
                        /\ [](T(v) => []T(v))
    <2> USE <1>ext
    <2>1. W(S) /\ T(v) <=> W(S \cup {v})
        OBVIOUS
    <2>2. ASSUME NEW u \in HonestValidators
          PROVE  IndInv /\ T(u) /\ [Next]_vars => T(u)'
        BY StepFrame DEF Voters
    <2>3. /\ IndInv /\ W(S) /\ [Next]_vars => W(S)'
          /\ IndInv /\ T(v) /\ [Next]_vars => T(v)'
        BY <2>2
    <2> HIDE DEF T, W
    <2> QED BY <2>1, <2>3, PTL DEF LSpec
<1>base. Lift({})
    <2>1. W({})
        OBVIOUS
    <2> HIDE DEF W
    <2> QED BY <2>1, PTL
<1>step. ASSUME NEW S \in SUBSET HonestValidators, IsFiniteSet(S), Lift(S), NEW v \in HonestValidators \ S
         PROVE  Lift(S \cup {v})
    <2>1. LSpec => (E ~> T(v))
        BY QuorumNodeProgress
    <2>2. LSpec => /\ [](W(S) /\ T(v) <=> W(S \cup {v}))
                   /\ [](W(S) => []W(S))
                   /\ [](T(v) => []T(v))
        BY <1>ext
    <2> HIDE DEF T, W
    <2> QED BY <1>step, <2>1, <2>2, PTL
<1>all. Lift(HonestValidators)
    <2> HIDE DEF Lift
    <2> QED BY <1>base, <1>step, HonestValidatorsFinite, FS_Induction, Isa
<1>q. IndInv /\ W(HonestValidators) => Justified(b)
    BY QuorumAssumption DEF Justified, Voters, IndInv, HonestVotesFinalized
<1> HIDE DEF W
<1> QED BY <1>all, <1>q, PTL DEF LSpec

(**************************************************************************)
(* If the honest validators have recorded the mandatory blocks below the  *)
(* justified mandatory block $b$, then an honest validator $v$ eventually *)
(* records $b$. The best finalized block of $v$ reaches $b$               *)
(* (BestFinalizedCatchUp). From then on, until $v$ has recorded $b$, its  *)
(* best justified block lies below $b$                                    *)
(* (MandatoryBlocksJustifiedUpToBestJustified), so $b$ is its current     *)
(* mandatory block (CurrentMandatoryReaches) and ReceiveJustified(v, b)   *)
(* is enabled whenever $v$ is at the "Receive" step, which is infinitely  *)
(* often (PCInfReceive). Strong fairness forces the step, which records   *)
(* $b$.                                                                   *)
(**************************************************************************)
LEMMA MandatoryBlockReachesNode ==
ASSUME NEW b, b \in Blocks, NEW v, v \in HonestValidators
PROVE  LSpec => (IsMandatory(b) /\ CaughtUp(height[b] - 1) /\ Justified(b) ~> b \in mandatoryBlocks[v])
<1> DEFINE E == IsMandatory(b) /\ CaughtUp(height[b] - 1) /\ Justified(b)
           G == height[bestFinalized[v]] >= height[b]
           Q == b \in mandatoryBlocks[v]
<1>1. E => Finalized(b)
    BY DEF IsMandatory
<1>2. IndInv /\ E /\ [Next]_vars => E'
    BY StableStep DEF IsMandatory
<1>3. IndInv /\ E /\ G /\ [Next]_vars => G'
    BY StepFrame, IndInvStep DEF IsMandatory, IndInv, TypeOK, Heights
<1>4. IndInv /\ E /\ G /\ ~Q => currentMandatory[v] = b /\ height[bestJustified[v]] < height[b]
    BY RecordedMandatoryFacts, CurrentMandatoryReaches DEF IndInv, TypeOK, Heights, MandatoryBlocksJustifiedUpToBestJustified
<1>5. IndInv /\ E /\ G /\ ~Q /\ <<ReceiveJustified(v, b)>>_vars => Q'
    BY <1>4 DEF ReceiveJustified, updateMandatorySet, IndInv, TypeOK
<1>6. IndInv /\ E /\ G /\ ~Q /\ pc[v] = "Receive" => ENABLED <<ReceiveJustified(v, b)>>_vars
    BY <1>4, ExpandENABLED DEF ReceiveJustified, updateCurrentMandatory, updateMandatorySet, IndInv, TypeOK, Heights, vars
<1>7. LSpec => SF_vars(ReceiveJustified(v, b))
    BY Isa DEF LSpec, L
<1>8. LSpec => (Finalized(b) ~> G)
    BY BestFinalizedCatchUp
<1>9. LSpec => []<>(pc[v] = "Receive")
    BY PCInfReceive
<1> QED BY <1>1, <1>2, <1>3, <1>5, <1>6, <1>7, <1>8, <1>9, PTL DEF LSpec

(**************************************************************************)
(* If the honest validators have recorded the mandatory blocks below the  *)
(* mandatory block $b$, then eventually all of them have recorded $b$.    *)
(* Block $b$ is eventually justified (QuorumOnB), and then each honest    *)
(* validator eventually records it (MandatoryBlockReachesNode). A         *)
(* recorded block stays recorded, so by induction over the finite subsets *)
(* of HonestValidators, eventually all honest validators have recorded    *)
(* $b$.                                                                   *)
(**************************************************************************)
LEMMA MandatoryBlockReachesAll ==
ASSUME NEW b, b \in Blocks
PROVE  LSpec => (IsMandatory(b) /\ CaughtUp(height[b] - 1) ~> \A v \in HonestValidators : b \in mandatoryBlocks[v])
<1> DEFINE E == IsMandatory(b) /\ CaughtUp(height[b] - 1)
           T(v) == b \in mandatoryBlocks[v]
           W(S) == \A v \in S : T(v)
           Lift(S) == LSpec => (E /\ Justified(b) ~> W(S))
<1>ext. ASSUME NEW S, S \in SUBSET HonestValidators, NEW v, v \in HonestValidators
        PROVE  LSpec => /\ [](W(S) /\ T(v) <=> W(S \cup {v}))
                        /\ [](W(S) => []W(S))
                        /\ [](T(v) => []T(v))
    <2> USE <1>ext
    <2>1. W(S) /\ T(v) <=> W(S \cup {v})
        OBVIOUS
    <2>2. ASSUME NEW u \in HonestValidators
          PROVE  IndInv /\ T(u) /\ [Next]_vars => T(u)'
        BY StepFrame
    <2>3. /\ IndInv /\ W(S) /\ [Next]_vars => W(S)'
          /\ IndInv /\ T(v) /\ [Next]_vars => T(v)'
        BY <2>2
    <2> HIDE DEF T, W
    <2> QED BY <2>1, <2>3, PTL DEF LSpec
<1>base. Lift({})
    <2>1. W({})
        OBVIOUS
    <2> HIDE DEF W
    <2> QED BY <2>1, PTL
<1>step. ASSUME NEW S \in SUBSET HonestValidators, IsFiniteSet(S), Lift(S), NEW v \in HonestValidators \ S
         PROVE  Lift(S \cup {v})
    <2>1. LSpec => (E /\ Justified(b) ~> T(v))
        BY MandatoryBlockReachesNode
    <2>2. LSpec => /\ [](W(S) /\ T(v) <=> W(S \cup {v}))
                   /\ [](W(S) => []W(S))
                   /\ [](T(v) => []T(v))
        BY <1>ext
    <2> HIDE DEF T, W
    <2> QED BY <1>step, <2>1, <2>2, PTL
<1>all. Lift(HonestValidators)
    <2> HIDE DEF Lift
    <2> QED BY <1>base, <1>step, HonestValidatorsFinite, FS_Induction, Isa
<1>j. LSpec => (E ~> Justified(b))
    BY QuorumOnB
<1>e. IndInv /\ E /\ [Next]_vars => E'
    BY StableStep DEF IsMandatory
<1> QED BY <1>all, <1>j, <1>e, PTL DEF LSpec

(**************************************************************************)
(* Catching up with the finalized chain                                   *)
(**************************************************************************)

(**************************************************************************)
(* If block $b$ is finalized at height $k + 1$ and the honest validators  *)
(* have caught up to height $k$, then eventually they have caught up to   *)
(* height $k + 1$. A mandatory block at height $k + 1$ is $b$             *)
(* (UniqueBlockHeights). If $b$ is not mandatory, nothing remains to      *)
(* record; otherwise all honest validators eventually record $b$          *)
(* (MandatoryBlockReachesAll).                                            *)
(**************************************************************************)
LEMMA BlockCatchUp ==
ASSUME NEW k, k \in Nat, NEW b, b \in Blocks
PROVE  LSpec => (Finalized(b) /\ height[b] = k + 1 /\ CaughtUp(k) ~> CaughtUp(k + 1))
<1> DEFINE A == Finalized(b) /\ height[b] = k + 1 /\ CaughtUp(k)
           R == \A v \in HonestValidators : b \in mandatoryBlocks[v]
<1>1. IndInv /\ A /\ [Next]_vars => A'
    BY StepFrame, StableStep DEF CaughtUp
<1>2. A /\ IsMandatory(b) => IsMandatory(b) /\ CaughtUp(height[b] - 1)
    BY DEF CaughtUp
<1>3. IndInv /\ A /\ (~IsMandatory(b) \/ R) => CaughtUp(k + 1)
    BY DEF CaughtUp, IsMandatory, IndInv, TypeOK, Heights, UniqueBlockHeights
<1>4. LSpec => (IsMandatory(b) /\ CaughtUp(height[b] - 1) ~> R)
    BY MandatoryBlockReachesAll
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF LSpec

(**************************************************************************)
(* If some block is finalized at height $k + 1$ and the honest validators *)
(* have caught up to height $k$, then eventually they have caught up to   *)
(* height $k + 1$: BlockCatchUp for the block that is finalized at height *)
(* $k + 1$.                                                               *)
(**************************************************************************)
LEMMA HeightCatchUp ==
ASSUME NEW k, k \in Nat
PROVE  LSpec => (FinalizedAtHeight(k + 1) /\ CaughtUp(k) ~> CaughtUp(k + 1))
<1> DEFINE A(b) == Finalized(b) /\ height[b] = k + 1 /\ CaughtUp(k)
<1>1. LSpec => \A b \in Blocks : [](A(b) => <>CaughtUp(k + 1))
    <2> SUFFICES ASSUME NEW b \in Blocks
                 PROVE  LSpec => [](A(b) => <>CaughtUp(k + 1))
        OBVIOUS
    <2>1. LSpec => (A(b) ~> CaughtUp(k + 1))
        BY BlockCatchUp
    <2> QED BY <2>1, PTL
<1>2. (\A b \in Blocks : [](A(b) => <>CaughtUp(k + 1))) <=> [](\A b \in Blocks : A(b) => <>CaughtUp(k + 1))
    OBVIOUS
<1>3. (\A b \in Blocks : A(b) => <>CaughtUp(k + 1))
      => (FinalizedAtHeight(k + 1) /\ CaughtUp(k) => <>CaughtUp(k + 1))
    BY DEF FinalizedAtHeight
<1> QED BY <1>1, <1>2, <1>3, PTL

(**************************************************************************)
(* Once a block is finalized at height $k$, eventually every honest       *)
(* validator has recorded every mandatory block of height at most $k$.    *)
(**************************************************************************)
CatchUp(k) ==
    LSpec => (FinalizedAtHeight(k) ~> CaughtUp(k))

(**************************************************************************)
(* CatchUp(k) holds for every height $k$, by induction on $k$. Every      *)
(* mandatory block at height 0 lies at or below the best justified block  *)
(* of each honest validator, so it is recorded in every state             *)
(* (MandatoryBlocksJustifiedUpToBestJustified), which gives CatchUp(0).   *)
(* If a block is finalized at height $k + 1$, then its parent is          *)
(* finalized at height $k$ (NonGenesisParentExists), so by the induction  *)
(* hypothesis the honest validators eventually have caught up to height   *)
(* $k$, and HeightCatchUp applies.                                        *)
(**************************************************************************)
LEMMA CatchUpInduction == \A k \in Nat : CatchUp(k)
<1>f. ASSUME NEW k, k \in Nat
      PROVE  LSpec => /\ [](FinalizedAtHeight(k + 1) => FinalizedAtHeight(k))
                      /\ [](FinalizedAtHeight(k + 1) => []FinalizedAtHeight(k + 1))
    <2> USE <1>f
    <2>1. IndInv /\ FinalizedAtHeight(k + 1) => FinalizedAtHeight(k)
        BY DEF FinalizedAtHeight, IndInv, TypeOK, Heights, NonGenesisParentExists, ValidParent, Finalized, Proposed
    <2>2. IndInv /\ FinalizedAtHeight(k + 1) /\ [Next]_vars => FinalizedAtHeight(k + 1)'
        BY StepFrame DEF FinalizedAtHeight
    <2> QED BY <2>1, <2>2, PTL DEF LSpec
<1>1. CatchUp(0)
    <2>1. IndInv => CaughtUp(0)
        BY RecordedMandatoryFacts DEF CaughtUp, IndInv, TypeOK, Heights, MandatoryBlocksJustifiedUpToBestJustified
    <2> QED BY <2>1, PTL DEF CatchUp, LSpec
<1>2. ASSUME NEW k \in Nat, CatchUp(k)
      PROVE  CatchUp(k + 1)
    <2>1. LSpec => (FinalizedAtHeight(k + 1) /\ CaughtUp(k) ~> CaughtUp(k + 1))
        BY HeightCatchUp
    <2>2. LSpec => /\ [](FinalizedAtHeight(k + 1) => FinalizedAtHeight(k))
                   /\ [](FinalizedAtHeight(k + 1) => []FinalizedAtHeight(k + 1))
        BY <1>f
    <2> QED BY <1>2, <2>1, <2>2, PTL DEF CatchUp
<1> QED BY <1>1, <1>2, NatInduction, Isa

(**************************************************************************)
(* Every mandatory block $b$ is eventually recorded by all honest         *)
(* validators: for each height $k$, a mandatory block at height $k$ stays *)
(* one, and CatchUp(k) applies to it. The heights are natural numbers     *)
(* (TypeOK), so this covers the height of $b$.                            *)
(**************************************************************************)
LEMMA MandatoryBlockRecorded ==
ASSUME NEW b, b \in Blocks
PROVE  LSpec => (IsMandatory(b) ~> \A v \in HonestValidators : b \in mandatoryBlocks[v])
<1> DEFINE R == \A v \in HonestValidators : b \in mandatoryBlocks[v]
           M(k) == IsMandatory(b) /\ height[b] = k
<1>1. LSpec => \A k \in Nat : [](M(k) => <>R)
    <2> SUFFICES ASSUME NEW k, k \in Nat
                 PROVE  LSpec => [](M(k) => <>R)
        OBVIOUS
    <2>1. M(k) => FinalizedAtHeight(k)
        BY DEF IsMandatory, FinalizedAtHeight
    <2>2. IndInv /\ M(k) /\ [Next]_vars => M(k)'
        BY StepFrame DEF IsMandatory
    <2>3. M(k) /\ CaughtUp(k) => R
        BY DEF CaughtUp
    <2>4. CatchUp(k)
        BY CatchUpInduction
    <2> QED BY <2>1, <2>2, <2>3, <2>4, PTL DEF CatchUp, LSpec
<1>2. (\A k \in Nat : [](M(k) => <>R)) <=> [](\A k \in Nat : M(k) => <>R)
    OBVIOUS
<1>3. IndInv /\ (\A k \in Nat : M(k) => <>R) => (IsMandatory(b) => <>R)
    BY DEF IndInv, TypeOK, Heights
<1> QED BY <1>1, <1>2, <1>3, PTL DEF LSpec

(**************************************************************************)
(* Liveness theorems for mandatory blocks                                 *)
(**************************************************************************)

(**************************************************************************)
(* Every mandatory block is eventually justified, in every behavior of    *)
(* Spec: the block is eventually recorded by the honest validators        *)
(* (MandatoryBlockRecorded), of which there is at least one, and a block  *)
(* that an honest validator has recorded is mandatory                     *)
(* (RecordedBlocksMandatory) and justified                                *)
(* (MandatoryBlocksBelowBestJustified and                                 *)
(* MandatoryBlocksJustifiedUpToBestJustified).                            *)
(**************************************************************************)
THEOREM MandatoryJustifiedTheorem == Spec => MandatoryJustified
<1> SUFFICES ASSUME NEW b, b \in Blocks
             PROVE  Spec => (IsMandatory(b) ~> Justified(b))
    BY DEF MandatoryJustified
<1>1. IndInv /\ (\A v \in HonestValidators : b \in mandatoryBlocks[v]) => Justified(b)
    BY RecordedMandatoryFacts, QuorumAssumption DEF IndInv, MandatoryBlocksBelowBestJustified, MandatoryBlocksJustifiedUpToBestJustified, RecordedBlocksMandatory
<1>2. LSpec => (IsMandatory(b) ~> \A v \in HonestValidators : b \in mandatoryBlocks[v])
    BY MandatoryBlockRecorded
<1> QED BY <1>1, <1>2, SpecImpliesLSpec, PTL DEF LSpec

(**************************************************************************)
(* Every justified mandatory block is eventually recorded by all honest   *)
(* validators, in every behavior of Spec (MandatoryBlockRecorded).        *)
(**************************************************************************)
THEOREM MandatoryAcceptedTheorem == Spec => MandatoryAccepted
<1> SUFFICES ASSUME NEW b, b \in Blocks
             PROVE  Spec => (IsMandatory(b) /\ Justified(b) ~> \A v \in HonestValidators : b \in mandatoryBlocks[v])
    BY DEF MandatoryAccepted
<1>1. LSpec => (IsMandatory(b) ~> \A v \in HonestValidators : b \in mandatoryBlocks[v])
    BY MandatoryBlockRecorded
<1> QED BY <1>1, SpecImpliesLSpec, PTL

(**************************************************************************)
(* Liveness of the environment: finalization progress                     *)
(**************************************************************************)

(**************************************************************************)
(* Finalization progress: whenever a proposed block has a finalized       *)
(* parent, a block at its height is eventually finalized. The block       *)
(* itself need not be finalized, since a block on another fork at the     *)
(* same height may be finalized first.                                    *)
(**************************************************************************)
FinalizationProgress ==
    \A b \in Blocks :
        Proposed(b) /\ Finalized(parent[b]) ~> FinalizedAtHeight(height[b])

(**************************************************************************)
(* Finalization progress holds for every behavior of Spec. A proposed     *)
(* block $b$ with a finalized parent stays one (StepFrame). Until a block *)
(* is finalized at the height of $b$, no finalized block is as high as    *)
(* $b$, since the finalized chain has no gaps                             *)
(* (FinalizedChainCompleteFromInv), so Finalize(b) is enabled, and its    *)
(* weak fairness forces the step, which finalizes $b$.                    *)
(**************************************************************************)
THEOREM FinalizationProgressTheorem == Spec => FinalizationProgress
<1> SUFFICES ASSUME NEW b, b \in Blocks
             PROVE  Spec => (Proposed(b) /\ Finalized(parent[b]) ~> FinalizedAtHeight(height[b]))
    BY DEF FinalizationProgress
<1> DEFINE P == Proposed(b) /\ Finalized(parent[b])
           Q == FinalizedAtHeight(height[b])
<1>1. IndInv /\ P /\ [Next]_vars => P'
    BY StepFrame DEF IndInv, TypeOK
<1>2. IndInv /\ <<Finalize(b)>>_vars => Q'
    BY DEF Finalize, FinalizedAtHeight, Finalized, IndInv, TypeOK
<1>3. IndInv /\ P /\ ~Q => ENABLED <<Finalize(b)>>_vars
    BY FinalizedChainCompleteFromInv, ExpandENABLED DEF Finalize, Finalized, Proposed, FinalizedChainComplete, FinalizedAtHeight, IndInv, TypeOK, Heights, vars
<1>4. LSpec => WF_vars(Finalize(b))
    BY Isa DEF LSpec, L
<1> QED BY <1>1, <1>2, <1>3, <1>4, SpecImpliesLSpec, PTL DEF LSpec

=============================================================================
