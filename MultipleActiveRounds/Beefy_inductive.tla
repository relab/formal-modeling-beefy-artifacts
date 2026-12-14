--------------------- MODULE Beefy_inductive --------------------------------
(**************************************************************************)
(* The inductive invariant IndInv of the BEEFY specification, the derived *)
(* chain properties used by its proof, the five safety properties of the  *)
(* paper, and their conjunction Safe. Beefy_proofs.tla proves             *)
(* Spec => []IndInv, a theorem for each safety property, and              *)
(* Spec => []Safe.                                                        *)
(*                                                                        *)
(* IndInv is minimal in the sense that each conjunct is used either by    *)
(* the proof that another conjunct is preserved, by the proof of Safe, or *)
(* by the liveness proofs; properties that follow from the other          *)
(* conjuncts in the same state (EpochMonotone, FinalizedChainComplete,    *)
(* and four properties of the recorded mandatory blocks) are proved as    *)
(* lemmas instead.                                                        *)
(**************************************************************************)
EXTENDS Beefy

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
(* Derived properties of the recorded mandatory blocks                    *)
(**************************************************************************)

(**************************************************************************)
(* The following four properties follow from RecordedMandatoryBlocks and  *)
(* RecordedBlocksJustifiedAndVoted in the same state (lemma               *)
(* RecordedMandatoryFacts in Beefy_proofs.tla), so they are not conjuncts *)
(* of IndInv. The proofs cite them by name.                               *)
(**************************************************************************)

(**************************************************************************)
(* For every honest validator $v$, every mandatory block up to and        *)
(* including $bestJustified[v]$ is justified and recorded in              *)
(* $mandatoryBlocks[v]$.                                                  *)
(**************************************************************************)
MandatoryBlocksJustifiedUpToBestJustified ==
    \A v \in HonestValidators :
        \A b \in Blocks :
            /\ IsMandatory(b)
            /\ height[b] <= height[bestJustified[v]]
            => 
            Justified(b) /\ b \in mandatoryBlocks[v]

(**************************************************************************)
(* Every block recorded in $mandatoryBlocks[v]$ by an honest validator    *)
(* $v$ is finalized and not above $bestJustified[v]$.                     *)
(**************************************************************************)
MandatoryBlocksBelowBestJustified ==
    \A v \in HonestValidators :
        \A b \in mandatoryBlocks[v] :
            /\ Finalized(b)
            /\ height[b] <= height[bestJustified[v]]

(**************************************************************************)
(* Every honest validator $v$ has voted for every mandatory block at or   *)
(* below its best justified block.                                        *)
(**************************************************************************)
MandatoryBlocksVotedUpToBestJustified ==
    \A v \in HonestValidators :
        \A b \in Blocks :
            /\ IsMandatory(b)
            /\ height[b] <= height[bestJustified[v]]
            =>
            v \in Voters(b)

(**************************************************************************)
(* Every block recorded in $mandatoryBlocks[v]$ by an honest validator    *)
(* $v$ is mandatory.                                                      *)
(**************************************************************************)
RecordedBlocksMandatory ==
    \A v \in HonestValidators :
        \A b \in mandatoryBlocks[v] : IsMandatory(b)

(**************************************************************************)
(* Derived chain properties                                               *)
(**************************************************************************)

(**************************************************************************)
(* Epochs do not decrease along the finalized chain. This follows from    *)
(* NonGenesisParentExists and UniqueBlockHeights (lemma                   *)
(* EpochMonotoneFromInv in Beefy_proofs.tla), so it is not a conjunct of  *)
(* IndInv.                                                                *)
(**************************************************************************)
EpochMonotone ==
    \A b1, b2 \in Blocks :
        /\ Finalized(b1)
        /\ Finalized(b2)
        /\ height[b1] <= height[b2]
        => epoch[b1] <= epoch[b2]

(**************************************************************************)
(* The finalized chain has no gaps: below every finalized block, every    *)
(* height is occupied by a finalized block. This follows from             *)
(* NonGenesisParentExists (lemma FinalizedChainCompleteFromInv in         *)
(* Beefy_proofs.tla), so it is not a conjunct of IndInv.                  *)
(**************************************************************************)
FinalizedChainComplete ==
    \A b \in Blocks :
        Finalized(b)
        =>
        (\A h \in Nat :
            h <= height[b]
            => \E c \in Blocks : height[c] = h /\ Finalized(c))

(**************************************************************************)
(* Safety Properties                                                      *)
(**************************************************************************)

(**************************************************************************)
(* Every block whose voters form a quorum is finalized. This rests on     *)
(* quorum intersection: the quorum contains an honest validator, and      *)
(* honest validators vote only for finalized blocks, so faulty validators *)
(* alone never form a quorum, not even for a block on a fork.             *)
(**************************************************************************)
QuorumFinalized ==
    \A b \in Blocks : Voters(b) \in Quorums => Finalized(b)

(**************************************************************************)
(* No two distinct justified blocks share a height, so justified blocks   *)
(* never conflict, even though proposed blocks may fork. It follows from  *)
(* UniqueBlockHeights, since justified blocks are finalized.              *)
(**************************************************************************)
JustifiedAgreement ==
    \A b1, b2 \in Blocks :
        /\ Justified(b1)
        /\ Justified(b2)
        /\ height[b1] = height[b2]
        => b1 = b2

(**************************************************************************)
(* The finalized blocks form a single chain, the canonical chain: every   *)
(* finalized block of positive height has a finalized parent exactly one  *)
(* height below it, and no two distinct finalized blocks share a height.  *)
(* The second conjunct is UniqueBlockHeights.                             *)
(**************************************************************************)
FinalizedChain ==
    /\ \A b \in Blocks :
          /\ Finalized(b)
          /\ height[b] > 0
          => /\ Finalized(parent[b])
             /\ height[parent[b]] = height[b] - 1
    /\ \A b1, b2 \in Blocks :
          /\ Finalized(b1)
          /\ Finalized(b2)
          /\ height[b1] = height[b2]
          => b1 = b2

(**************************************************************************)
(* If a mandatory block lies below an active round of an honest validator *)
(* $v$, then $v$ has recorded it in $mandatoryBlocks[v]$.                 *)
(**************************************************************************)
MandatoryBelowRounds ==
    \A v \in HonestValidators : 
        \A r \in activeRounds[v] : 
            \A b \in Blocks : 
                /\ IsMandatory(b)
                /\ height[b] < r
                => b \in mandatoryBlocks[v]

(**************************************************************************)
(* If a block is justified, then every mandatory block at or below its    *)
(* height is justified.                                                   *)
(**************************************************************************)
MandatoryInOrder == 
    \A b \in Blocks : 
        Justified(b) 
        => 
        (\A c \in Blocks :
            /\ IsMandatory(c)
            /\ height[c] <= height[b]
            => 
            Justified(c))

(**************************************************************************)
(* The conjunction of the five safety properties.                         *)
(**************************************************************************)
Safe ==
    /\ QuorumFinalized
    /\ JustifiedAgreement
    /\ FinalizedChain
    /\ MandatoryBelowRounds
    /\ MandatoryInOrder

=============================================================================
