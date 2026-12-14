--------------------- MODULE Beefy_figures ---------------------------------
(**************************************************************************)
(* TLAPS checks that three of the paper's TLA+ figures (macros in         *)
(* Document/journal-2026/content/tla_snippets.tex) are equivalent to the  *)
(* definitions of Beefy.tla that they show:                               *)
(*   - CastVote (fig:castvote): the figure inlines castVote and folds the *)
(*     disjuncts VoteMandatory and VoteNonMandatory of CastVote, whose    *)
(*     guards are complementary in every state satisfying TypeOK, into    *)
(*     one LET-bound round r, as in Algorithm 1 of the paper;             *)
(*   - Propose (fig:environment): the figure inlines ValidParent and      *)
(*     propose and drops the conjunct height[p] + 1 = height[p] + 1;      *)
(*   - Environment and System (fig:spec-overview): the figure writes      *)
(*     System flat, one disjunct per kind of validator action.            *)
(* The other figures differ from the module only by notation, unfolded    *)
(* definitions, layout, and elided lists of UNCHANGED variables. No other *)
(* module depends on this one.                                            *)
(**************************************************************************)
EXTENDS Beefy, TLAPS

(**************************************************************************)
(* The figure of CastVote, written with the module's identifiers: the     *)
(* paper writes bestJustified, bestFinalized, currentMandatory,           *)
(* activeRounds, votes, and Blocks as J, F, E, A, V, and B, and           *)
(* NextPowerOfTwo[x] as p(x).                                             *)
(**************************************************************************)
CastVoteFigure(v) ==
    /\ pc[v] = "Vote"
    /\ LET x == ((height[bestFinalized[v]] - height[bestJustified[v]]) + 1) \div 2
           r == IF height[bestJustified[v]] < height[currentMandatory[v]]
                THEN height[currentMandatory[v]]
                ELSE height[bestJustified[v]] + NextPowerOfTwo[x]
       IN  IF r <= height[bestFinalized[v]]
           THEN /\ activeRounds' = [activeRounds EXCEPT ![v] = @ \cup {r}]
                /\ votes' = votes \cup {[validator |-> v, block |-> b] :
                                            b \in {c \in Blocks : Finalized(c) /\ height[c] = r}}
           ELSE UNCHANGED <<activeRounds, votes>>
    /\ pc' = [pc EXCEPT ![v] = "Receive"]
    /\ UNCHANGED <<bestFinalized, bestJustified, currentMandatory, mandatoryBlocks, height, status, parent, epoch>>

(**************************************************************************)
(* Under TypeOK, the figure and CastVote(v) define the same action.       *)
(**************************************************************************)
THEOREM CastVoteFigureEquivalent ==
    ASSUME TypeOK, NEW v \in HonestValidators
    PROVE  CastVote(v) <=> CastVoteFigure(v)
BY DEF TypeOK, Heights, CastVote, CastVoteFigure, VoteMandatory, VoteNonMandatory, castVote

(**************************************************************************)
(* The figure of Propose, written with the module's identifiers and with  *)
(* the full list of UNCHANGED variables, which the figure elides.         *)
(**************************************************************************)
ProposeFigure(b, p, e) ==
    /\ ~Proposed(b)
    /\ Proposed(p)
    /\ epoch[p] <= e
    /\ height' = [height EXCEPT ![b] = height[p] + 1]
    /\ parent' = [parent EXCEPT ![b] = p]
    /\ epoch' = [epoch EXCEPT ![b] = e]
    /\ status' = [status EXCEPT ![b] = "Proposed"]
    /\ UNCHANGED <<activeRounds, bestJustified, bestFinalized, currentMandatory, pc, mandatoryBlocks, votes>>

(**************************************************************************)
(* The figure and Propose(b, p, e) define the same action.                *)
(**************************************************************************)
THEOREM ProposeFigureEquivalent ==
    ASSUME NEW b, NEW p, NEW e
    PROVE  Propose(b, p, e) <=> ProposeFigure(b, p, e)
BY DEF Propose, ProposeFigure, ValidParent, propose

(**************************************************************************)
(* The figure's Environment and System, written with the module's         *)
(* identifiers. The figure writes System flat, one disjunct per kind of   *)
(* validator action, where the module factors it as                       *)
(* CorrectStep \/ FaultyStep.                                             *)
(**************************************************************************)
EnvironmentFigure ==
    \/ \E b, p \in Blocks, e \in Epochs : Propose(b, p, e)
    \/ \E b \in Blocks : Finalize(b)

SystemFigure ==
    \/ \E v \in HonestValidators, b \in Blocks : ReceiveFinalized(v, b) \/ ReceiveJustified(v, b)
    \/ \E v \in HonestValidators : CastVote(v)
    \/ \E v \in FaultyValidators, b \in Blocks : FaultyVote(v, b)

(**************************************************************************)
(* The figure and the module define the same Environment and System, and  *)
(* hence the same Next == Environment \/ System.                          *)
(**************************************************************************)
THEOREM EnvironmentFigureEquivalent == Environment <=> EnvironmentFigure
BY DEF Environment, EnvironmentFigure

THEOREM SystemFigureEquivalent == System <=> SystemFigure
BY DEF System, SystemFigure, CorrectStep, FaultyStep

=============================================================================
