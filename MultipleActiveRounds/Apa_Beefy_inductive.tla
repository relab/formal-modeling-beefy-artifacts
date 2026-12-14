--------------------- MODULE Apa_Beefy_inductive ---------------------------
(**************************************************************************)
(* Apalache harness for checking that the inductive invariant IndInv is   *)
(* inductive on a finite instance of the specification in its typed form  *)
(* Apa_Beefy.tla. It extends Apa_MC_Beefy.tla, which defines the model    *)
(* and the safety properties Safe.                                        *)
(*                                                                        *)
(* IndInv and its conjuncts are copies of those of Beefy_inductive.tla,   *)
(* which cannot be imported here: it extends Beefy.tla, which has no type *)
(* annotations and defines a recursive function. Keep them in step with   *)
(* Beefy_inductive.tla.                                                   *)
(*                                                                        *)
(* Premise (i) of the inductive invariance rule is checked with initial   *)
(* predicate Init, invariant MC_IndInv, and 0 steps; premise (ii) with    *)
(* initial predicate MC_IndInit, invariant MC_IndInv, and 1 step; and     *)
(* that the inductive invariant implies the safety properties with        *)
(* initial predicate MC_IndInit, invariant Safe, and 0 steps:             *)
(*                                                                        *)
(*   apalache-mc check --init=Init --inv=MC_IndInv --length=0             *)
(*       Apa_Beefy_inductive.tla                                          *)
(*   apalache-mc check --init=MC_IndInit --inv=MC_IndInv --length=1       *)
(*       Apa_Beefy_inductive.tla                                          *)
(*   apalache-mc check --init=MC_IndInit --inv=Safe --length=0            *)
(*       Apa_Beefy_inductive.tla                                          *)
(**************************************************************************)
EXTENDS Apa_MC_Beefy

(**************************************************************************)
(* Invariants that constitute the inductive invariant                     *)
(**************************************************************************)

(**************************************************************************)
(* Every proposed block of positive height has a valid parent: the parent *)
(* is proposed, one height lower, and in the same or an earlier epoch.    *)
(* The parent of a finalized block is finalized.                          *)
(**************************************************************************)
NonGenesisParentExists ==
    \A b \in Blocks :
        /\ Proposed(b)
        /\ height[b] > 0
        =>
        /\ ValidParent(parent[b], height[b], epoch[b])
        /\ Finalized(b) => Finalized(parent[b])

(**************************************************************************)
(* Each height has at most one finalized block. Together with             *)
(* NonGenesisParentExists, the finalized blocks form a single chain,      *)
(* while proposed blocks may fork at any proposed block.                  *)
(**************************************************************************)
UniqueBlockHeights ==
    \A b1, b2 \in Blocks :
        /\ Finalized(b1)
        /\ Finalized(b2)
        /\ height[b1] = height[b2]
        => 
        b1 = b2

(**************************************************************************)
(* For every honest validator $v$, $bestFinalized[v]$ and                 *)
(* $bestJustified[v]$ are finalized, and $bestFinalized[v]$ is at least   *)
(* as high as $bestJustified[v]$.                                         *)
(**************************************************************************)
BestBlocksFinalized ==
    \A v \in HonestValidators :
        /\ Finalized(bestFinalized[v])
        /\ Finalized(bestJustified[v])
        /\ height[bestFinalized[v]] >= height[bestJustified[v]]

(**************************************************************************)
(* The active rounds of an honest validator $v$ are not above its best    *)
(* finalized block: a round is activated only if $v$ has received the     *)
(* finalized block at that height.                                        *)
(**************************************************************************)
ActiveRoundsBelowBestFinalized ==
    \A v \in HonestValidators :
        \A r \in activeRounds[v] :
            r <= height[bestFinalized[v]]

(**************************************************************************)
(* If an honest validator $v$ has voted for a block $b$ above its best    *)
(* justified block, then the height of $b$ is an active round of $v$:     *)
(* rounds are removed only when $bestJustified[v]$ reaches them.          *)
(**************************************************************************)
VotesImplyActiveRounds ==
    \A v \in HonestValidators :
        \A b \in Blocks :
            /\ v \in Voters(b)
            /\ height[b] > height[bestJustified[v]]
            => 
            height[b] \in activeRounds[v]

(**************************************************************************)
(* Honest validators vote only for finalized blocks. Since every quorum   *)
(* contains an honest validator, every block whose voters form a quorum   *)
(* is therefore finalized (lemma QuorumIsFinalized).                      *)
(**************************************************************************)
HonestVotesFinalized ==
    \A b \in Blocks :
        \A v \in Voters(b) :
            v \in HonestValidators => Finalized(b)

(**************************************************************************)
(* For every honest validator $v$, $mandatoryBlocks[v]$ holds exactly the *)
(* mandatory blocks up to and including $bestJustified[v]$.               *)
(**************************************************************************)
RecordedMandatoryBlocks ==
    \A v \in HonestValidators :
        mandatoryBlocks[v] =
            {b \in Blocks : IsMandatory(b) /\ height[b] <= height[bestJustified[v]]}

(**************************************************************************)
(* For every honest validator $v$, $currentMandatory[v]$ is a mandatory   *)
(* block.                                                                 *)
(**************************************************************************)
CurrentMandatoryPointsToMandatory ==
    \A v \in HonestValidators :
        IsMandatory(currentMandatory[v])

(**************************************************************************)
(* While an honest validator $v$ has not recorded the justification of    *)
(* its current mandatory block ($height[bestJustified[v]] <               *)
(* height[currentMandatory[v]]$), it has no active round above that       *)
(* block: $v$ votes only for the mandatory block until it is justified.   *)
(**************************************************************************)
ActiveRoundsAfterJustifiedCurrentMandatory ==
    \A v \in HonestValidators :
        height[bestJustified[v]] < height[currentMandatory[v]]
        =>
        \A r \in activeRounds[v] :
            r <= height[currentMandatory[v]]

(**************************************************************************)
(* For every honest validator $v$, every mandatory block below            *)
(* $currentMandatory[v]$ is recorded in $mandatoryBlocks[v]$, and hence   *)
(* justified (RecordedBlocksJustifiedAndVoted).                           *)
(**************************************************************************)
MandatoryEarlierBlocksRecorded ==
    \A v \in HonestValidators :
        \A b \in Blocks :
            /\ IsMandatory(b)
            /\ height[b] < height[currentMandatory[v]]
            => 
            b \in mandatoryBlocks[v]

(**************************************************************************)
(* If an honest validator $v$ has recorded the justification of its       *)
(* current mandatory block ($height[bestJustified[v]] >=                  *)
(* height[currentMandatory[v]]$), then $bestFinalized[v]$ lies in the     *)
(* epoch of $currentMandatory[v]$: otherwise $currentMandatory[v]$ would  *)
(* have advanced to the next session.                                     *)
(**************************************************************************)
CurrentMandatoryJustifiedEpoch ==
    \A v \in HonestValidators :
        height[bestJustified[v]] >= height[currentMandatory[v]]
        =>
        epoch[bestFinalized[v]] = epoch[currentMandatory[v]]

(**************************************************************************)
(* Every block recorded in $mandatoryBlocks[v]$ by an honest validator    *)
(* $v$ is justified, and $v$ has voted for it: $v$ records a mandatory    *)
(* block only when it accepts its justification proof, and only when the  *)
(* block is its current mandatory block, for which it has voted           *)
(* (ReceiveReadyCurrentMandatoryVoted). The votes of $v$ are not needed   *)
(* for safety; the liveness proofs use them to show that every honest     *)
(* validator eventually votes for every mandatory block, even one that    *)
(* is justified first.                                                    *)
(**************************************************************************)
RecordedBlocksJustifiedAndVoted ==
    \A v \in HonestValidators :
        \A b \in mandatoryBlocks[v] :
            Justified(b) /\ v \in Voters(b)

(**************************************************************************)
(* If an honest validator $v$ is at the "Receive" step and has received   *)
(* its current mandatory block ($height[currentMandatory[v]] <=           *)
(* height[bestFinalized[v]]$) but not yet recorded its justification,     *)
(* then $v$ has voted for that block. This conjunct is not needed for     *)
(* safety; the liveness proofs use it as a stable fact.                   *)
(**************************************************************************)
ReceiveReadyCurrentMandatoryVoted ==
    \A v \in HonestValidators :
        /\ pc[v] = "Receive"
        /\ height[bestJustified[v]] < height[currentMandatory[v]]
        /\ height[currentMandatory[v]] <= height[bestFinalized[v]]
        => 
        v \in Voters(currentMandatory[v])

(**************************************************************************)
(* The inductive invariant: the type invariant and the conjuncts above.   *)
(**************************************************************************)
IndInv ==
    /\ TypeOK
    /\ NonGenesisParentExists
    /\ UniqueBlockHeights
    /\ BestBlocksFinalized
    /\ ActiveRoundsBelowBestFinalized
    /\ VotesImplyActiveRounds
    /\ HonestVotesFinalized
    /\ RecordedMandatoryBlocks
    /\ CurrentMandatoryPointsToMandatory
    /\ ActiveRoundsAfterJustifiedCurrentMandatory
    /\ MandatoryEarlierBlocksRecorded
    /\ CurrentMandatoryJustifiedEpoch
    /\ RecordedBlocksJustifiedAndVoted
    /\ ReceiveReadyCurrentMandatoryVoted

(**************************************************************************)
(* The invariant of the Apalache runs for premises (i) and (ii).          *)
(**************************************************************************)
MC_IndInv == IndInv

(**************************************************************************)
(* The initial predicate of the run for premise (ii): every state that    *)
(* satisfies the inductive invariant. Apalache needs an initial predicate *)
(* to assign a value to every variable before it uses the variable.       *)
(* TypeOK, the first conjunct of IndInv, does so for every variable but   *)
(* $votes$, whose type it states as $votes \subseteq VoteMessage$, so the *)
(* first conjunct below assigns $votes$. It is equivalent to that         *)
(* conjunct of TypeOK, so MC_IndInit is equivalent to IndInv.             *)
(**************************************************************************)
MC_IndInit ==
    /\ votes \in SUBSET VoteMessage
    /\ IndInv

=============================================================================
