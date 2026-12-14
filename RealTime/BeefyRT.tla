--------------------------- MODULE BeefyRT ----------------------------------
(**************************************************************************)
(* A real-time model of BEEFY's round selection, for bounding how far the *)
(* justification layer lags behind the finality layer.                    *)
(*                                                                        *)
(* The model is simpler than Beefy.tla: there are no mandatory blocks and *)
(* no epochs, and the finalized blocks form a single chain, so a block is *)
(* identified by its height. As in Beefy.tla, the validators are the      *)
(* honest and the faulty validators, and a justification proof needs the  *)
(* votes of a quorum. A faulty validator keeps no state and may vote, at  *)
(* any time, for any height that it could have received, that is, that    *)
(* was finalized at least $delta$ ago.                                    *)
(*                                                                        *)
(* Time is a global clock $now$ that Tick advances by one. Every message, *)
(* a finalized block or a vote, sent at time $t$ is received by every     *)
(* honest validator at some time in $[t + delta, t + Delta]$: a receive   *)
(* is enabled only once $delta$ has passed, and Tick is disabled while a  *)
(* message whose delay $Delta$ has passed is still not received. The      *)
(* finality layer finalizes the next height at least $K * delta$ after    *)
(* the previous one, as it needs $K$ message delays per block.            *)
(*                                                                        *)
(* The variables fTime, jTime, and jVal are history variables: Init sets  *)
(* them to expressions of the other variables, every action sets them to  *)
(* expressions of the old values of all variables, and no other conjunct  *)
(* mentions them. They record when the views of the validators changed,   *)
(* and to which height the justified view jumped, for use in the          *)
(* inductive invariant.                                                   *)
(*                                                                        *)
(* This module is the base of the real-time models. Its next-state        *)
(* relation consists of the steps of the environment (EnvNext), of the    *)
(* honest validators (HonestNext), and of the faulty validators           *)
(* (FaultyNext). BeefyRTSilent.tla drops FaultyNext, so that the faulty   *)
(* validators are silent, and BeefyRTEveryBlock.tla replaces HonestNext   *)
(* by voting on every block.                                              *)
(**************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS
    \* The honest validators.
    HonestValidators,
    \* The faulty validators.
    FaultyValidators,
    \* The quorums.
    Quorums,
    \* Minimum and maximum message delay.
    delta, Delta,
    \* Number of message delays the finality layer needs per block.
    K

(**************************************************************************)
(* All validators: the honest and the faulty validators.                  *)
(**************************************************************************)
Validators == HonestValidators \cup FaultyValidators

ASSUMPTION ConstantsAssumption ==
    /\ HonestValidators /= {}
    /\ IsFiniteSet(HonestValidators)
    /\ delta \in Nat \ {0}
    /\ Delta \in Nat
    /\ delta <= Delta
    /\ K \in Nat \ {0}

(**************************************************************************)
(* The sets of honest and faulty validators are disjoint.                 *)
(**************************************************************************)
ASSUMPTION DisjointValidators == HonestValidators \cap FaultyValidators = {}

(**************************************************************************)
(* The quorum assumption of Beefy.tla:                                    *)
(*  - Every quorum is a subset of Validators.                             *)
(*  - Any two quorums intersect in at least one honest validator.         *)
(*  - Any superset of a quorum (within Validators) is also a quorum.      *)
(*  - The honest validators HonestValidators form a quorum.               *)
(*                                                                        *)
(* In the standard instantiation with $N = 3f + 1$ validators of which at *)
(* most $f$ are faulty, the quorums are the sets of at least $2f + 1$     *)
(* validators.                                                            *)
(**************************************************************************)
ASSUMPTION QuorumAssumption ==
    /\ \A Q \in Quorums : Q \subseteq Validators
    /\ \A Q1, Q2 \in Quorums : \E v \in HonestValidators : v \in (Q1 \cap Q2)
    /\ \A Q \in Quorums : \A S \in SUBSET Validators :
           Q \subseteq S => S \in Quorums
    /\ HonestValidators \in Quorums

(**************************************************************************)
(* Heights and times are natural numbers. Heights is a separate name only *)
(* so that a model-checking harness can bound it.                         *)
(**************************************************************************)
Heights == Nat

(**************************************************************************)
(* Minimum time between two finalizations.                                *)
(**************************************************************************)
FinPeriod == K * delta

(**************************************************************************)
(* $MaxFin(x)$ is the largest number of heights finalized in a half-open  *)
(* time span $(s, s + x]$ of length $x$: $x / FinPeriod$ rounded up.      *)
(**************************************************************************)
MaxFin(x) == (x + FinPeriod - 1) \div FinPeriod

(**************************************************************************)
(* At most Gamma heights are finalized in a closed time span of length    *)
(* Delta - delta, which, since time is discrete, contains the same times  *)
(* as a half-open span of length Delta - delta + 1. So at most Gamma      *)
(* receivable heights lie above the finalized height of an honest         *)
(* validator.                                                             *)
(**************************************************************************)
Gamma == MaxFin(Delta - delta + 1)

(**************************************************************************)
(* At most AlphaStar heights are finalized in a closed time span of       *)
(* length 2 Delta - delta: the lag bound of voting on every block.        *)
(**************************************************************************)
AlphaStar == MaxFin(2 * Delta - delta + 1)

(**************************************************************************)
(* $NextPowerOfTwo[x]$ is the smallest power of two at least $x$.         *)
(**************************************************************************)
NextPowerOfTwo[x \in Nat] ==
    IF x <= 1 THEN 1 ELSE 2 * NextPowerOfTwo[(x + 1) \div 2]

(**************************************************************************)
(* The power-of-two jump of the round selection for a gap $x > 0$         *)
(* between a validator's highest finalized and justified heights.         *)
(**************************************************************************)
Jump(x) == NextPowerOfTwo[(x + 1) \div 2]

(**************************************************************************)
(* The round a validator with highest justified height $j$ and highest    *)
(* finalized height $f > j$ votes in.                                     *)
(**************************************************************************)
Round(j, f) == j + Jump(f - j)

VARIABLES
    \* The global clock.
    now,
    \* The highest finalized height; heights 0..fin are finalized.
    fin,
    \* finTime[h] is the time at which height h was finalized.
    finTime,
    \* Highest finalized and highest justified height of each validator.
    bestFinalized, bestJustified,
    \* Active rounds of each validator.
    activeRounds,
    \* voteTime[v][h] is the time honest validator v voted for h, or -1 if
    \* it has not.
    voteTime,
    \* fVoteTime[f][h] is the time faulty validator f voted for h, or -1 if
    \* it has not.
    fVoteTime,
    \* History: fTime[v][h] is the time bestFinalized[v] first reached h,
    \* or -1 if it has not.
    fTime,
    \* History: jTime[v][h] is the time bestJustified[v] first reached h,
    \* or -1 if it has not, and jVal[v][h] the value it took then.
    jTime, jVal

(**************************************************************************)
(* Tuple of all state variables used by the stuttering form $[Next]_vars$ *)
(* and by action enabledness reasoning.                                   *)
(**************************************************************************)
vars == <<now, fin, finTime, bestFinalized, bestJustified, activeRounds, voteTime, fVoteTime, fTime, jTime, jVal>>

(**************************************************************************)
(* Global type invariant requiring every state variable to remain within  *)
(* its intended function, set, or message domain.                         *)
(**************************************************************************)
TypeOK ==
    /\ now \in Nat
    /\ fin \in Heights
    /\ finTime \in [Heights -> Nat]
    /\ bestFinalized \in [HonestValidators -> Heights]
    /\ bestJustified \in [HonestValidators -> Heights]
    /\ activeRounds \in [HonestValidators -> SUBSET Heights]
    /\ voteTime \in [HonestValidators -> [Heights -> Int]]
    /\ fVoteTime \in [FaultyValidators -> [Heights -> Int]]
    /\ fTime \in [HonestValidators -> [Heights -> Int]]
    /\ jTime \in [HonestValidators -> [Heights -> Int]]
    /\ jVal \in [HonestValidators -> [Heights -> Heights]]

(**************************************************************************)
(* The validators, honest and faulty, that voted for $h$ at or before     *)
(* time $t$.                                                              *)
(**************************************************************************)
VotersBy(h, t) ==
    {u \in HonestValidators : 0 <= voteTime[u][h] /\ voteTime[u][h] <= t}
    \cup {f \in FaultyValidators : 0 <= fVoteTime[f][h] /\ fVoteTime[f][h] <= t}

(**************************************************************************)
(* The validators that voted for $h$ at or before time $t$ form a quorum: *)
(* $h$ is justified, and its justification proof is complete by time $t$. *)
(**************************************************************************)
VotesSentBy(h, t) == 
    VotersBy(h, t) \in Quorums

Init ==
    /\ now = 0
    /\ fin = 0
    /\ finTime = [h \in Heights |-> 0]
    /\ bestFinalized = [v \in HonestValidators |-> 0]
    /\ bestJustified = [v \in HonestValidators |-> 0]
    /\ activeRounds = [v \in HonestValidators |-> {}]
    /\ voteTime = [v \in HonestValidators |->
                     [h \in Heights |-> IF h = 0 THEN 0 ELSE -1]]
    /\ fVoteTime = [f \in FaultyValidators |->
                      [h \in Heights |-> IF h = 0 THEN 0 ELSE -1]]
    /\ fTime = [v \in HonestValidators |->
                  [h \in Heights |-> IF h = 0 THEN 0 ELSE -1]]
    /\ jTime = [v \in HonestValidators |->
                  [h \in Heights |-> IF h = 0 THEN 0 ELSE -1]]
    /\ jVal = [v \in HonestValidators |-> [h \in Heights |-> 0]]

(**************************************************************************)
(* The finality layer finalizes the next height.                          *)
(**************************************************************************)
Finalize ==
    /\ fin + 1 \in Heights
    /\ finTime[fin] + FinPeriod <= now
    /\ fin' = fin + 1
    /\ finTime' = [finTime EXCEPT ![fin + 1] = now]
    /\ UNCHANGED <<now, bestFinalized, bestJustified, activeRounds, voteTime, fVoteTime, fTime, jTime, jVal>>

(**************************************************************************)
(* Validator $v$, with highest justified height $j$ and highest finalized *)
(* height $f$, votes in round $Round(j, f)$ if $f > j$, and its active    *)
(* rounds become $rounds$ plus that round. A validator sends at most one  *)
(* vote per height, so a repeated vote keeps the time of the first one.   *)
(**************************************************************************)
castVote(v, j, f, rounds) ==
    IF j < f
    THEN /\ activeRounds' = [activeRounds EXCEPT ![v] = rounds \cup {Round(j, f)}]
         /\ voteTime' = IF voteTime[v][Round(j, f)] < 0
                        THEN [voteTime EXCEPT ![v][Round(j, f)] = now]
                        ELSE voteTime
    ELSE /\ activeRounds' = [activeRounds EXCEPT ![v] = rounds]
         /\ voteTime' = voteTime

(**************************************************************************)
(* Validator $v$ receives the finalized height $h$, at least $delta$      *)
(* after it was finalized, and votes.                                     *)
(**************************************************************************)
ReceiveFinalized(v, h) ==
    /\ bestFinalized[v] < h
    /\ h <= fin
    /\ finTime[h] + delta <= now
    /\ bestFinalized' = [bestFinalized EXCEPT ![v] = h]
    /\ castVote(v, bestJustified[v], h, activeRounds[v])
    /\ fTime' = [fTime EXCEPT ![v] =
                   [x \in Heights |-> IF bestFinalized[v] < x /\ x <= h
                                      THEN now
                                      ELSE fTime[v][x]]]
    /\ UNCHANGED <<now, fin, finTime, bestJustified, fVoteTime, jTime, jVal>>

(**************************************************************************)
(* Validator $v$ receives the justification of height $h$, at least       *)
(* $delta$ after its justification proof was complete, prunes its rounds  *)
(* at or below $h$, and votes.                                            *)
(**************************************************************************)
ReceiveJustified(v, h) ==
    /\ bestJustified[v] < h
    /\ h <= bestFinalized[v]
    /\ VotesSentBy(h, now - delta)
    /\ bestJustified' = [bestJustified EXCEPT ![v] = h]
    /\ castVote(v, h, bestFinalized[v], {r \in activeRounds[v] : r > h})
    /\ jTime' = [jTime EXCEPT ![v] =
                   [x \in Heights |-> IF bestJustified[v] < x /\ x <= h
                                      THEN now
                                      ELSE jTime[v][x]]]
    /\ jVal' = [jVal EXCEPT ![v] =
                  [x \in Heights |-> IF bestJustified[v] < x /\ x <= h
                                     THEN h
                                     ELSE jVal[v][x]]]
    /\ UNCHANGED <<now, fin, finTime, bestFinalized, fVoteTime, fTime>>

(**************************************************************************)
(* Time advances, unless a message whose maximum delay has passed is      *)
(* still not received by some honest validator.                           *)
(**************************************************************************)
Tick ==
    /\ \A v \in HonestValidators : \A h \in 0..fin :
           finTime[h] + Delta <= now => h <= bestFinalized[v]
    /\ \A v \in HonestValidators : \A h \in Heights :
           VotesSentBy(h, now - Delta) => h <= bestJustified[v]
    /\ now' = now + 1
    /\ UNCHANGED <<fin, finTime, bestFinalized, bestJustified, activeRounds, voteTime, fVoteTime, fTime, jTime, jVal>>

(**************************************************************************)
(* Faulty validator $f$ votes for height $h$, once, at any time after it  *)
(* could have received $h$.                                               *)
(**************************************************************************)
FaultyVote(f, h) ==
    /\ h <= fin
    /\ finTime[h] + delta <= now
    /\ fVoteTime[f][h] < 0
    /\ fVoteTime' = [fVoteTime EXCEPT ![f][h] = now]
    /\ UNCHANGED <<now, fin, finTime, bestFinalized, bestJustified, activeRounds, voteTime, fTime, jTime, jVal>>

(**************************************************************************)
(* The steps of the environment: the finality layer finalizes the next    *)
(* height, or time advances.                                              *)
(**************************************************************************)
EnvNext == Finalize \/ Tick

(**************************************************************************)
(* The steps of the honest validators: BEEFY's round selection.           *)
(**************************************************************************)
HonestNext ==
    \E v \in HonestValidators, h \in Heights :
        \/ ReceiveFinalized(v, h)
        \/ ReceiveJustified(v, h)

(**************************************************************************)
(* The steps of the faulty validators.                                    *)
(**************************************************************************)
FaultyNext == \E f \in FaultyValidators, h \in Heights : FaultyVote(f, h)

Next == EnvNext \/ HonestNext \/ FaultyNext

Spec == Init /\ [][Next]_vars

(**************************************************************************)
(* Weak fairness of Tick and of the receive actions of every honest       *)
(* validator for every height. Finalize and the faulty votes need no      *)
(* fairness condition: only a message that an honest validator has not    *)
(* received in time can stop time.                                        *)
(**************************************************************************)
Fairness ==
    /\ WF_vars(Tick)
    /\ \A v \in HonestValidators, h \in Heights :
           /\ WF_vars(ReceiveFinalized(v, h))
           /\ WF_vars(ReceiveJustified(v, h))

FairSpec == Spec /\ Fairness

(**************************************************************************)
(* Time advances: the clock reaches every time.                           *)
(**************************************************************************)
TimeAdvances == \A t \in Nat : now = 0 ~> now = t

(**************************************************************************)
(* No honest validator's highest finalized height exceeds any honest      *)
(* validator's highest justified height by more than $a$.                 *)
(**************************************************************************)
LagBound(a) ==
    \A v1, v2 \in HonestValidators : bestFinalized[v1] - bestJustified[v2] <= a

(**************************************************************************)
(* Every receivable height, finalized at least $delta$ ago, lies at most  *)
(* $d$ above the finalized height of every honest validator.              *)
(**************************************************************************)
ReceiveBound(d) ==
    \A v \in HonestValidators : \A h \in 0..fin :
        finTime[h] + delta <= now => h - bestFinalized[v] <= d

(**************************************************************************)
(* No honest validator's highest finalized height exceeds any honest      *)
(* validator's highest finalized height by more than $d$.                 *)
(**************************************************************************)
FinalizedSpread(d) ==
    \A v1, v2 \in HonestValidators : bestFinalized[v1] - bestFinalized[v2] <= d

(**************************************************************************)
(* Every height whose justification proof has been complete for more than *)
(* $d$ is at or below the justified height of every honest validator:     *)
(* each of them has received its justification, or that of a higher       *)
(* height.                                                                *)
(**************************************************************************)
JustifiedWithin(d) ==
    \A v \in HonestValidators : \A h \in Heights :
        VotesSentBy(h, now - d - 1) => h <= bestJustified[v]

=============================================================================
