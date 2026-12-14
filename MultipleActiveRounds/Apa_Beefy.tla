--------------------- MODULE Apa_Beefy -------------------------------------
(**************************************************************************)
(* A copy of the BEEFY specification Beefy.tla for the symbolic model     *)
(* checker Apalache, which needs the type of every constant and variable  *)
(* at its declaration. It differs from Beefy.tla in two ways only:        *)
(*                                                                        *)
(* 1. Constants, variables, and some definitions carry Apalache type      *)
(* annotations, which use the aliases of typedefs.tla.                    *)
(*                                                                        *)
(* 2. Apalache does not support recursive functions, so VoteNonMandatory  *)
(* uses the operator MC_NextPowerOfTwo instead of the recursive function  *)
(* NextPowerOfTwo of Beefy.tla; the two agree for arguments up to 64.     *)
(*                                                                        *)
(* Keep the definitions in step with Beefy.tla.                           *)
(**************************************************************************)
EXTENDS Integers, FiniteSets, typedefs

(**************************************************************************)
(* PROTOCOL PARAMETERS                                                    *)
(**************************************************************************)
CONSTANTS
    \* Set of honest validators.
    \* @type: Set($validator);
    HonestValidators,
    \* Set of faulty validators, may be empty (unknown to honest validators).
    \* @type: Set($validator);
    FaultyValidators,
    \* Set of all quorums in the system (see QuorumAssumption).
    \* @type: Set(Set($validator));
    Quorums,
    \* The set of all blocks in the system.
    \* @type: Set($block);
    Blocks

(**************************************************************************)
(* Definitions                                                            *)
(**************************************************************************)

(**************************************************************************)
(* The set of all validators: the honest and the faulty validators.       *)
(**************************************************************************)
\* @type: Set($validator);
Validators == HonestValidators \cup FaultyValidators

(**************************************************************************)
(* Height domain for blocks. The height of a block that is not proposed   *)
(* is arbitrary; no action or invariant reads it.                         *)
(**************************************************************************)
\* @type: Set($height);
Heights == Nat

(**************************************************************************)
(* Epoch domain for blocks. As for heights, the epoch of a block that is  *)
(* not proposed is arbitrary.                                             *)
(**************************************************************************)
\* @type: Set($epoch);
Epochs == Nat

(**************************************************************************)
(* Assumptions                                                            *)
(**************************************************************************)

(**************************************************************************)
(* The sets of honest and faulty validators are disjoint.                 *)
(**************************************************************************)
ASSUMPTION DisjointValidators == HonestValidators \cap FaultyValidators = {}

(**************************************************************************)
(* Quorum Assumption (purely set-theoretic):                              *)
(*  - Every quorum is a subset of Validators.                             *)
(*  - Any two quorums intersect in at least one honest validator.         *)
(*  - Any superset of a quorum (within Validators) is also a quorum.      *)
(*  - The honest validators HonestValidators form a quorum, so honest     *)
(*    votes alone can justify a block (used by the liveness proofs).      *)
(* By the last two, the set Validators of all validators is a quorum.     *)
(*                                                                        *)
(* In the standard instantiation with $N = 3f + 1$ validators of which at *)
(* most $f$ are faulty, the quorums are the sets of at least $2f + 1$     *)
(* validators.                                                            *)
(**************************************************************************)
ASSUMPTION QuorumAssumption == 
    /\ \A Q \in Quorums : Q \subseteq Validators
    /\ \A Q1, Q2 \in Quorums : \E v \in HonestValidators: v \in (Q1 \cap Q2)
    /\ \A Q \in Quorums: \A S \in SUBSET Validators: 
                        Q \subseteq S => S \in Quorums
    /\ HonestValidators \in Quorums

(**************************************************************************)
(* There is at least one block, so that the genesis block $gen$ exists.   *)
(**************************************************************************)
ASSUMPTION NonEmptyBlocks == Blocks /= {}

(**************************************************************************)
(* The set of honest validators is finite. This is used only by the       *)
(* liveness proofs, which aggregate per-validator progress into progress  *)
(* of a quorum and of all honest validators.                              *)
(**************************************************************************)
ASSUMPTION HonestValidatorsFinite == IsFiniteSet(HonestValidators)

(**************************************************************************)
(* Distinguished genesis block, used to initialize the chain and the      *)
(* local state of every honest validator.                                 *)
(**************************************************************************)
\* @type: () => $block;
gen == CHOOSE b \in Blocks : TRUE

(**************************************************************************)
(* Set of all well-typed vote messages over the validator and block       *)
(* universes: $[validator |-> v, block |-> b]$ is a vote of $v$ for $b$.  *)
(**************************************************************************)
\* @type: Set($vote);
VoteMessage == [validator: Validators, block: Blocks]

(**************************************************************************)
(* Protocol State Variables                                               *)
(**************************************************************************)
VARIABLES
    \* Mapping of honest validators to their active rounds (a set of heights).
    \* @type: $validator -> Set($height);
    activeRounds,
    \* Mapping of honest validators to their best BEEFY justified block.
    \* @type: $validator -> $block;
    bestJustified,
    \* Mapping of honest validators to their best GRANDPA finalized block.
    \* @type: $validator -> $block;
    bestFinalized,
    \* Mapping of honest validators to the mandatory block that starts their
    \* current session.
    \* @type: $validator -> $block;
    currentMandatory,
    \* Mapping of honest validators to the mandatory blocks they have justified.
    \* @type: $validator -> Set($block);
    mandatoryBlocks,
    \* Mapping of honest validators to their step: "Receive" or "Vote".
    \* @type: $validator -> $pc;
    pc,
    \* Set of all votes sent by validators (honest or faulty).
    \* @type: Set($vote);
    votes,
    \* Mapping of blocks to their height (arbitrary if not proposed).
    \* @type: $block -> $height;
    height,
    \* Mapping of blocks to their parent block (the block itself if not
    \* proposed).
    \* @type: $block -> $block;
    parent,
    \* Mapping of blocks to their status: "None" (not proposed), "Proposed",
    \* or "Finalized".
    \* @type: $block -> $status;
    status,
    \* Mapping of blocks to their epoch (arbitrary if not proposed).
    \* @type: $block -> $epoch;
    epoch

(**************************************************************************)
(* Tuple of all state variables used by the stuttering form $[Next]_vars$ *)
(* and by action enabledness reasoning.                                   *)
(**************************************************************************)
vars == <<activeRounds, bestJustified, bestFinalized, currentMandatory, mandatoryBlocks, pc, votes, height, status, parent, epoch>>

(**************************************************************************)
(* Global type invariant requiring every state variable to remain within  *)
(* its intended function, set, or message domain.                         *)
(**************************************************************************)
TypeOK ==
    /\ activeRounds \in [HonestValidators -> SUBSET Heights]
    /\ bestJustified \in [HonestValidators -> Blocks]
    /\ bestFinalized \in [HonestValidators -> Blocks]
    /\ currentMandatory \in [HonestValidators -> Blocks]
    /\ mandatoryBlocks \in [HonestValidators -> SUBSET Blocks]
    /\ pc \in [HonestValidators -> {"Receive", "Vote"}]
    /\ votes \subseteq VoteMessage
    /\ height \in [Blocks -> Heights]
    /\ status \in [Blocks -> {"None", "Proposed", "Finalized"}]
    /\ parent \in [Blocks -> Blocks]
    /\ epoch \in [Blocks -> Epochs]

(**************************************************************************)
(* The initial state of the system.                                       *)
(*  - Honest validator state:                                             *)
(*      1. $activeRounds$: every honest validator starts with no active   *)
(*         rounds (the empty set).                                        *)
(*      2. $bestJustified$, $bestFinalized$, $currentMandatory$: every    *)
(*         honest validator starts with the genesis block.                *)
(*      3. $mandatoryBlocks$: every honest validator starts with          *)
(*         $\{gen\}$.                                                     *)
(*      4. $pc$: every honest validator starts at the "Receive" step.     *)
(*  - Votes: a vote for genesis from every validator (honest and faulty), *)
(*    so genesis is BEEFY justified, and no other votes.                  *)
(*  - Block state:                                                        *)
(*      1. $height$: every block has height $0$; only the height of       *)
(*         genesis is meaningful, and Propose sets the height of every    *)
(*         other block.                                                   *)
(*      2. $status$: genesis is "Finalized"; all other blocks are "None". *)
(*      3. $parent$: every block is its own parent (meaningful only for   *)
(*         genesis; the parent of any other block is set when it is       *)
(*         proposed).                                                     *)
(*      4. $epoch$: every block has epoch $0$, as for $height$.           *)
(**************************************************************************)
Init ==
    \* Honest validator state
    /\ activeRounds = [v \in HonestValidators |-> {}]
    /\ bestJustified = [v \in HonestValidators |-> gen]
    /\ bestFinalized = [v \in HonestValidators |-> gen]
    /\ currentMandatory = [v \in HonestValidators |-> gen]
    /\ mandatoryBlocks = [v \in HonestValidators |-> {gen}]
    /\ pc = [v \in HonestValidators |-> "Receive"]
    \* Votes
    /\ votes = {[validator |-> v, block |-> gen] : v \in Validators}
    \* Block State
    /\ height = [b \in Blocks |-> 0]
    /\ status = [[b \in Blocks |-> "None"] EXCEPT ![gen] = "Finalized"]
    /\ parent = [b \in Blocks |-> b]
    /\ epoch = [b \in Blocks |-> 0]

(**************************************************************************)
(* Block $b$ is proposed iff its status is "Proposed" or "Finalized".     *)
(* Propose sets the status of a new block to "Proposed", and Finalize     *)
(* sets it to "Finalized".                                                *)
(**************************************************************************)
Proposed(b) == 
    status[b] \in {"Proposed", "Finalized"}

(**************************************************************************)
(* A block $p$ is a valid parent for a block with height $h$ and epoch    *)
(* $e$ iff:                                                               *)
(*  - The parent block $p$ has already been proposed.                     *)
(*  - The parent block's height is exactly one less than $h$.             *)
(*  - The parent block's epoch is at most $e$ ($epoch[p] <= e$).          *)
(*                                                                        *)
(* Note: epochs may stay the same along a chain (e.g. 0 -> 0 -> 0 -> 0)   *)
(* or skip values (e.g. 0 -> 0 -> 2 -> 2 -> 2), but never decrease.       *)
(**************************************************************************)
ValidParent(p, h, e) == 
    /\ Proposed(p)
    /\ h = height[p] + 1
    /\ epoch[p] <= e

(**************************************************************************)
(* Helper operator that updates the block state when block $b$ is         *)
(* proposed with parent $p$, height $h$, and epoch $e$. The status of $b$ *)
(* becomes "Proposed"; it becomes "Finalized" only if Finalize(b) is      *)
(* taken later.                                                           *)
(**************************************************************************)
propose(b, p, h, e) ==
    /\ height' = [height EXCEPT ![b] = h]
    /\ parent' = [parent EXCEPT ![b] = p]
    /\ epoch' = [epoch EXCEPT ![b] = e]
    /\ status' = [status EXCEPT ![b] = "Proposed"]

(**************************************************************************)
(* Block $b$ is GRANDPA finalized iff its status is "Finalized". A        *)
(* finalized block is also proposed.                                      *)
(**************************************************************************)
Finalized(b) == 
    status[b] = "Finalized"

(**************************************************************************)
(* Propose a new block $b$ with parent $p$ in epoch $e$ iff:              *)
(*  - Block $b$ has not been proposed yet (hence $b /= p$, since $p$ is   *)
(*    proposed).                                                          *)
(*  - Block $p$ is a valid parent for height $height[p] + 1$ and epoch    *)
(*    $e$.                                                                *)
(*                                                                        *)
(* The parent may be any proposed block, so several blocks may be         *)
(* proposed on the same parent and the proposed blocks form a tree,       *)
(* including branches below the latest finalized block and branches that  *)
(* lost finalization. Blocks on such branches are never finalized, since  *)
(* Finalize(b) requires a finalized parent and a height above every       *)
(* finalized block, and hence only faulty validators vote for them. The   *)
(* finality layer finalizes one child of the latest finalized block at a  *)
(* time through Finalize(b).                                              *)
(**************************************************************************)
Propose(b, p, e) ==
    /\ ~Proposed(b)
    /\ ValidParent(p, height[p] + 1, e)
    /\ propose(b, p, height[p] + 1, e)
    /\ UNCHANGED <<activeRounds, bestJustified, bestFinalized, currentMandatory, pc, mandatoryBlocks, votes>>

(**************************************************************************)
(* The validators that have voted for block $b$.                          *)
(**************************************************************************)
Voters(b) == 
    {v \in Validators : \E m \in votes : m.validator = v /\ m.block = b}

(**************************************************************************)
(* Block $b$ is BEEFY justified iff it is finalized and the set of        *)
(* validators that voted for it is a quorum (a quorum certificate). The   *)
(* specification relies only on the abstract QuorumAssumption; in the     *)
(* standard instantiation with $N = 3f + 1$ validators, a quorum          *)
(* certificate has at least $2f + 1$ votes.                               *)
(*                                                                        *)
(* Note: requiring $b$ to be finalized loses nothing: every block whose   *)
(* voters form a quorum is finalized (QuorumFinalizedTheorem in           *)
(* Beefy_proofs.tla), since every quorum contains an honest validator and *)
(* honest validators vote only for finalized blocks.                      *)
(**************************************************************************)
Justified(b) == 
    /\ Finalized(b)
    /\ Voters(b) \in Quorums

(**************************************************************************)
(* Finalize block $b$ (GRANDPA finalization) iff:                         *)
(*  - Block $b$ has been proposed.                                        *)
(*  - Block $b$ is not already finalized.                                 *)
(*  - The parent of $b$ is finalized.                                     *)
(*  - Every finalized block has height strictly less than $height[b]$.    *)
(*                                                                        *)
(* Since Propose sets $height[b] = height[parent[b]] + 1$, the last two   *)
(* conditions make $parent[b]$ the highest finalized block, so the        *)
(* finality layer extends a single chain one block at a time, choosing    *)
(* one of the forks above the latest finalized block. While GRANDPA can   *)
(* finalize several blocks at once, this specification finalizes one      *)
(* block per step.                                                        *)
(**************************************************************************)
Finalize(b) ==
    /\ Proposed(b)
    /\ ~Finalized(b)
    /\ Finalized(parent[b])
    /\ \A c \in Blocks :
        Finalized(c) => height[c] < height[b]
    /\ status' = [status EXCEPT ![b] = "Finalized"]
    /\ UNCHANGED <<activeRounds, bestJustified, bestFinalized, currentMandatory, pc, mandatoryBlocks, votes, height, parent, epoch>>

(**************************************************************************)
(* Returns the mandatory block of the first epoch after the epoch of $m$  *)
(* that contains a finalized block, as seen by a validator whose best     *)
(* finalized block is $f$: among the finalized blocks with epoch greater  *)
(* than $epoch[m]$ and height at most $height[f]$, the one of smallest    *)
(* height. Capping at $height[f]$ makes explicit that a validator only    *)
(* uses blocks it has received; when $f$ lies in an epoch later than that *)
(* of $m$, the cap does not change the result. If no such block exists,   *)
(* the CHOOSE yields an unspecified value; its only caller,               *)
(* updateCurrentMandatory, uses the result only when $f$ lies in an epoch *)
(* later than that of $m$.                                                *)
(**************************************************************************)
\* @type: ($block, $block) => $block;
MandatoryAfter(m, f) ==
    LET
        \* @type: Set($block);
        B == {b \in Blocks : epoch[b] > epoch[m] /\ Finalized(b) /\ height[b] <= height[f]}
    IN  CHOOSE b \in B : (\A c \in B : height[b] <= height[c])

(**************************************************************************)
(* Helper operator that advances the session start (mandatory block) of   *)
(* honest validator $v$, where $j$ and $f$ are the best justified and the *)
(* best finalized block of $v$ after the current step. With $m =          *)
(* currentMandatory[v]$, the session start advances iff:                  *)
(*                                                                        *)
(*  - Block $j$ is the current mandatory block, or $m$ is already         *)
(*    recorded in $mandatoryBlocks[v]$.                                   *)
(*  - Block $f$ lies in a later epoch than $m$ ($epoch[f] > epoch[m]$).   *)
(*                                                                        *)
(* In every reachable state, the first condition holds iff $m$ is in      *)
(* $mandatoryBlocks[v]$ after the step: ReceiveJustified records $j$ when *)
(* $j = m$, and ReceiveFinalized passes $j = bestJustified[v]$, which is  *)
(* $m$ only if $m$ is already recorded.                                   *)
(*                                                                        *)
(* If both conditions hold, $currentMandatory[v]$ becomes                 *)
(* MandatoryAfter($m$, $f$), the first finalized block of                 *)
(* the first later epoch that contains a finalized block; otherwise       *)
(* $currentMandatory$ is unchanged.                                       *)
(*                                                                        *)
(* Both receive actions need this update: the guard of ReceiveJustified   *)
(* accepts only blocks of the epoch of $currentMandatory[v]$, so without  *)
(* the update in ReceiveFinalized a validator could never receive the     *)
(* justification of a later mandatory block.                              *)
(**************************************************************************)
updateCurrentMandatory(v, j, f) ==
    LET m == currentMandatory[v]
        M == mandatoryBlocks[v]
    IN  IF (j = m \/ m \in M) /\ epoch[f] > epoch[m]
        THEN currentMandatory' = [currentMandatory EXCEPT ![v] = MandatoryAfter(m, f)]
        ELSE currentMandatory' = currentMandatory

(**************************************************************************)
(* Honest validator $v$ receives the GRANDPA finalized block $b$ iff:     *)
(*  - Validator $v$ is at the "Receive" step ($pc[v] = "Receive"$).       *)
(*  - Block $b$ is GRANDPA finalized.                                     *)
(*  - Block $b$ is higher than the best finalized block of $v$            *)
(*    ($height[b] > height[bestFinalized[v]]$).                           *)
(*                                                                        *)
(* If these conditions hold, then:                                        *)
(*  - $bestFinalized[v]$ is set to $b$.                                   *)
(*  - The step is set to "Vote", so that $v$ next casts a vote.           *)
(*  - $currentMandatory[v]$ is advanced if needed                         *)
(*    (updateCurrentMandatory).                                           *)
(**************************************************************************)
ReceiveFinalized(v, b) ==
    /\ pc[v] = "Receive"
    /\ Finalized(b)
    /\ height[b] > height[bestFinalized[v]]
    /\ bestFinalized' = [bestFinalized EXCEPT ![v] = b]
    /\ pc' = [pc EXCEPT ![v] = "Vote"]
    /\ updateCurrentMandatory(v, bestJustified[v], b)
    /\ UNCHANGED <<activeRounds, bestJustified, mandatoryBlocks, votes, height, status, parent, epoch>>

(**************************************************************************)
(* Helper operator that adds block $b$ to $mandatoryBlocks[v]$ iff $b$ is *)
(* the current mandatory block $currentMandatory[v]$; otherwise           *)
(* $mandatoryBlocks$ is unchanged.                                        *)
(**************************************************************************)
updateMandatorySet(v, b) ==
    IF currentMandatory[v] = b
    THEN mandatoryBlocks' = [mandatoryBlocks EXCEPT ![v] = @ \cup {b}]
    ELSE mandatoryBlocks' = mandatoryBlocks

(**************************************************************************)
(* Honest validator $v$ receives the BEEFY justified block $b$ iff:       *)
(*  - Validator $v$ is at the "Receive" step ($pc[v] = "Receive"$).       *)
(*  - Block $b$ is BEEFY justified (and hence GRANDPA finalized).         *)
(*  - Block $b$ is higher than the best justified block of $v$            *)
(*    ($height[b] > height[bestJustified[v]]$).                           *)
(*  - Block $b$ is not higher than the best finalized block of $v$        *)
(*    ($height[bestFinalized[v]] >= height[b]$).                          *)
(*  - With $m = currentMandatory[v]$, one of these conditions holds:      *)
(*      1. Block $b$ is the current mandatory block ($b = m$).            *)
(*      2. Validator $v$ has already recorded $m$ as justified            *)
(*         ($m \in mandatoryBlocks[v]$), and $b$ is in the same epoch as  *)
(*         $m$.                                                           *)
(*                                                                        *)
(* If these conditions hold, then:                                        *)
(*  - $bestJustified[v]$ is set to $b$.                                   *)
(*  - The step is set to "Vote", so that $v$ next computes a round and    *)
(*    casts a vote.                                                       *)
(*  - Active rounds at or below $height[b]$ are removed.                  *)
(*  - $currentMandatory[v]$ is advanced if needed                         *)
(*    (updateCurrentMandatory).                                           *)
(*  - Block $b$ is added to $mandatoryBlocks[v]$ if it is the current     *)
(*    mandatory block (updateMandatorySet).                               *)
(*                                                                        *)
(* Note: until $v$ has recorded the justification of its current          *)
(* mandatory block, $bestJustified[v]$ can only be updated to that block  *)
(* itself, regardless of whether higher blocks are justified; a justified *)
(* block of a later epoch is accepted only once $currentMandatory[v]$ has *)
(* advanced to that epoch. In an actual implementation, the validator     *)
(* would likely query other validators for the missing BEEFY              *)
(* justification.                                                         *)
(**************************************************************************)
ReceiveJustified(v, b) ==
    LET m == currentMandatory[v]
    IN  /\ pc[v] = "Receive"
        /\ Justified(b)
        /\ height[b] > height[bestJustified[v]]
        /\ height[bestFinalized[v]] >= height[b]
        /\ \/ b = m
           \/ /\ m \in mandatoryBlocks[v]
              /\ epoch[b] = epoch[m]
        /\ bestJustified' = [bestJustified EXCEPT ![v] = b]
        /\ pc' = [pc EXCEPT ![v] = "Vote"]
        /\ activeRounds' = [activeRounds EXCEPT ![v] = {r \in activeRounds[v] : r > height[b]}]
        /\ updateCurrentMandatory(v, b, bestFinalized[v])
        /\ updateMandatorySet(v, b)
        /\ UNCHANGED <<bestFinalized, votes, height, status, parent, epoch>>

(**************************************************************************)
(* The smallest power of two greater than or equal to $x$, for $x \leq    *)
(* 64$. It replaces the recursive function NextPowerOfTwo of Beefy.tla,   *)
(* with which it agrees for these arguments, since Apalache does not      *)
(* support recursive functions.                                           *)
(**************************************************************************)
PowersOfTwo == {1, 2, 4, 8, 16, 32, 64}

MC_NextPowerOfTwo(x) ==
    CHOOSE y \in PowersOfTwo : y >= x /\ \A z \in PowersOfTwo : (z >= x) => y <= z

(**************************************************************************)
(* Helper operator that casts the vote of honest validator $v$ for round  *)
(* $r$:                                                                   *)
(*  - If $r <= height[bestFinalized[v]]$:                                 *)
(*      1. Add $r$ to the active rounds of $v$.                           *)
(*      2. Vote for the finalized block at height $r$ (other proposed     *)
(*         blocks at height $r$ lie on forks and receive no vote).        *)
(*  - Otherwise: the active rounds and the votes are unchanged.           *)
(**************************************************************************)
castVote(v, r) ==
    IF r <= height[bestFinalized[v]]
    THEN /\ activeRounds' = [activeRounds EXCEPT ![v] = @ \cup {r}]
         /\ votes' = votes \cup {[validator |-> v, block |-> b] :
                                     b \in {c \in Blocks : Finalized(c) /\ height[c] = r}}
    ELSE /\ activeRounds' = activeRounds
         /\ votes' = votes

(**************************************************************************)
(* Vote in the mandatory round of the current session. This case applies  *)
(* while the best justified block of $v$ is below its current mandatory   *)
(* block ($height[bestJustified[v]] < height[currentMandatory[v]]$), i.e. *)
(* $v$ has not yet recorded the justification of that block. The round    *)
(* number is the height of the mandatory block $currentMandatory[v]$.     *)
(**************************************************************************)
VoteMandatory(v) ==
    /\ height[bestJustified[v]] < height[currentMandatory[v]]
    /\ castVote(v, height[currentMandatory[v]])

(**************************************************************************)
(* Vote in a non-mandatory round. This case applies once the best         *)
(* justified block of $v$ has reached the height of its current mandatory *)
(* block ($height[bestJustified[v]] >= height[currentMandatory[v]]$). The *)
(* round number is                                                        *)
(*                                                                        *)
(*   $r = J + MC_NextPowerOfTwo(x)$ with $x = (F - J + 1) \div 2$,        *)
(* where $F = height[bestFinalized[v]]$ and                               *)
(* $J = height[bestJustified[v]]$.                                        *)
(*                                                                        *)
(* Polkadot's round selection algorithm also caps $r$ at the height of    *)
(* the next mandatory block. The cap is omitted here, as in Polkadot's    *)
(* implementation: both receive actions advance $currentMandatory[v]$     *)
(* eagerly (updateCurrentMandatory), so whenever this case applies,       *)
(* $bestFinalized[v]$ lies in the epoch of $currentMandatory[v]$ and no   *)
(* mandatory block lies above $currentMandatory[v]$ and at or below       *)
(* $bestFinalized[v]$ (invariant CurrentMandatoryJustifiedEpoch).         *)
(**************************************************************************)
VoteNonMandatory(v) ==
    LET
        \* @type: Int;
        x == ((height[bestFinalized[v]] - height[bestJustified[v]]) + 1) \div 2
        \* @type: $height;
        r == height[bestJustified[v]] + MC_NextPowerOfTwo(x)
    IN  /\ height[bestJustified[v]] >= height[currentMandatory[v]]
        /\ castVote(v, r)

(**************************************************************************)
(* Honest validator $v$ casts a vote iff it is at the "Vote" step         *)
(* ($pc[v] = "Vote"$), i.e. it has just received a GRANDPA finalized or a *)
(* BEEFY justified block. The round number $r$ is computed as follows     *)
(* (exactly one of the two cases applies):                                *)
(*  - If the best justified block of $v$ is below its current mandatory   *)
(*    block, $r$ is the height of the mandatory block (VoteMandatory).    *)
(*  - Otherwise, $r$ is $height[bestJustified[v]] + MC_NextPowerOfTwo(x)$ *)
(*    (VoteNonMandatory).                                                 *)
(*                                                                        *)
(* Then:                                                                  *)
(*  - If $r <= height[bestFinalized[v]]$, round $r$ is added to the       *)
(*    active rounds of $v$ and $v$ votes for the finalized block at       *)
(*    height $r$; otherwise no vote is cast (castVote).                   *)
(*  - In both cases the step is set to "Receive", so that $v$ is ready to *)
(*    receive a new block.                                                *)
(*                                                                        *)
(* Reference:                                                             *)
(*   https://spec.polkadot.network/sect-finality#defn-beefy-round-number  *)
(**************************************************************************)
CastVote(v) ==
    /\ pc[v] = "Vote"
    /\ \/ VoteMandatory(v)
       \/ VoteNonMandatory(v)
    /\ pc' = [pc EXCEPT ![v] = "Receive"]
    /\ UNCHANGED <<bestFinalized, bestJustified, currentMandatory, mandatoryBlocks, height, status, parent, epoch>>

(**************************************************************************)
(* Faulty validator $v$ votes for block $b$: any proposed block, at any   *)
(* time, including several blocks at the same height and blocks on forks  *)
(* that are never finalized. Faulty validators keep no local state.       *)
(**************************************************************************)
FaultyVote(v, b) == 
    /\ Proposed(b)
    /\ votes' = votes \cup {[validator |-> v, block |-> b]}
    /\ UNCHANGED <<activeRounds,bestFinalized, bestJustified, currentMandatory, pc, mandatoryBlocks, height, status, parent, epoch>>

(**************************************************************************)
(* Environment actions model external events:                             *)
(*  - Propose(b, p, e): a new block $b$ is proposed on parent $p$ in      *)
(*    epoch $e$.                                                          *)
(*  - Finalize(b): the finality layer (GRANDPA) finalizes the proposed    *)
(*    block $b$.                                                          *)
(**************************************************************************)
Environment ==
    \/ \E b, p \in Blocks : \E e \in Epochs : Propose(b, p, e)
    \/ \E b \in Blocks : Finalize(b)

(**************************************************************************)
(* Honest validator actions:                                              *)
(*  - ReceiveFinalized(v, b): validator $v$ receives the GRANDPA          *)
(*    finalized block $b$.                                                *)
(*  - ReceiveJustified(v, b): validator $v$ receives the BEEFY justified  *)
(*    block $b$.                                                          *)
(*  - CastVote(v): validator $v$ computes its next round and votes in it  *)
(*    if the round is not above its best finalized block.                 *)
(**************************************************************************)
CorrectStep == 
    \E v \in HonestValidators : 
        \/ \E b \in Blocks :
            \/ ReceiveFinalized(v, b)
            \/ ReceiveJustified(v, b)
        \/ CastVote(v)

(**************************************************************************)
(* Faulty validator actions: some faulty validator votes for some block.  *)
(* FaultyStep has no fairness condition, so faulty validators may also    *)
(* stay silent forever.                                                   *)
(**************************************************************************)
FaultyStep ==
    \E v \in FaultyValidators : \E b \in Blocks :
        FaultyVote(v, b)

(**************************************************************************)
(* System actions combine honest and faulty validator behavior:           *)
(*  - CorrectStep: actions of honest validators.                          *)
(*  - FaultyStep: votes of faulty validators.                             *)
(**************************************************************************)
System == 
    \/ CorrectStep
    \/ FaultyStep
    
(**************************************************************************)
(* The next-state relation combines environment and system actions.       *)
(**************************************************************************)
Next == Environment \/ System

(**************************************************************************)
(* Fairness conditions of the specification (see FAIRNESS.md):            *)
(*  - Weak fairness for Finalize(b): a block that stays finalizable is    *)
(*    eventually finalized. Once a block at the same or a greater height  *)
(*    is finalized, Finalize(b) is disabled forever, so this does not     *)
(*    force every proposed block to be finalized.                         *)
(*  - Weak fairness for CastVote(v): an honest validator at the "Vote"    *)
(*    step eventually casts its vote, since CastVote(v) stays enabled     *)
(*    until it is taken.                                                  *)
(*  - Weak fairness for ReceiveFinalized(v, b): it is disabled while $v$  *)
(*    is at the "Vote" step, but $v$ can take only finitely many          *)
(*    ReceiveJustified steps without a ReceiveFinalized step, since each  *)
(*    raises the height of $bestJustified[v]$, which stays at or below    *)
(*    that of $bestFinalized[v]$. If $v$ never received a block at least  *)
(*    as high as $b$, it would therefore eventually stay at the "Receive" *)
(*    step, with ReceiveFinalized(v, b) enabled.                          *)
(*  - Strong fairness for ReceiveJustified(v, b): $v$ may take a          *)
(*    ReceiveFinalized step every time it is at the "Receive" step, so    *)
(*    ReceiveJustified(v, b) may be enabled infinitely often but never    *)
(*    continuously.                                                       *)
(*                                                                        *)
(* Note: Propose and the faulty validators have no fairness conditions;   *)
(* block production may stop, and faulty validators may stay silent or    *)
(* vote arbitrarily at any time. No liveness property needs a fairness    *)
(* condition for Propose: each is about blocks that are already proposed. *)
(**************************************************************************)
L == 
    /\ \A b \in Blocks : WF_vars(Finalize(b))
    /\ \A v \in HonestValidators : WF_vars(CastVote(v))
    /\ \A v \in HonestValidators : \A b \in Blocks : 
            /\ WF_vars(ReceiveFinalized(v, b))
            /\ SF_vars(ReceiveJustified(v, b))

(**************************************************************************)
(* The overall specification of the BEEFY protocol: the initial state,    *)
(* the next-state relation, and the fairness conditions L.                *)
(**************************************************************************)
Spec == Init /\ [][Next]_vars /\ L

(**************************************************************************)
(* Block $b$ is mandatory iff:                                            *)
(*  - Block $b$ is finalized.                                             *)
(*  - Every finalized block $c$ in the same epoch as $b$ is at least as   *)
(*    high as $b$, i.e. $b$ is the first finalized block of its epoch.    *)
(*                                                                        *)
(* IsMandatory is not used by the actions of the specification; it is     *)
(* used by the invariants in Beefy_inductive.tla and by the proofs.       *)
(**************************************************************************)
IsMandatory(b) ==
    /\ Finalized(b)
    /\ \A c \in Blocks :
        Finalized(c) /\ epoch[c] = epoch[b] => height[b] <= height[c]

=============================================================================