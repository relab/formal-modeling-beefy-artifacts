package main

import "fmt"

// The validators of the strategy: three honest ones and a faulty one, with
// the quorums the sets of at least three of the four.
const (
	V0 = "v0"
	V1 = "v1"
	V2 = "v2"
	V3 = "v3"
)

// Dec is the validator among v1 and v2 that takes the justified height h:
// v2 takes the even and v1 the odd heights. Oth is the other one.
func Dec(h int) string {
	if h%2 == 0 {
		return V2
	}
	return V1
}

func Oth(h int) string {
	if h%2 == 0 {
		return V1
	}
	return V2
}

// Ladder is a state of the strategy of BeefyRTLadder.tla: a state of the
// model and the variables pc to iter, which record where the strategy is.
// Step mirrors the next-state relation LNext of that module action by
// action.
//
// Height h is finalized at time h. After a prefix of 33 steps, the strategy
// repeats one iteration for each height rec = 3, 4, ...:
//
//   - the validator of the parity of rec, and then v0, receive the
//     justification of rec;
//   - v2, v1, and v0 receive the newest receivable height (twice, a time
//     unit apart, if the iteration takes two time units);
//   - v3 votes for rec + 1, which completes its justification proof.
//
// So v0 holds every justified height, v2 only the even and v1 only the odd
// ones. In the iterations, every jump is even, so v2 votes in no odd and v1
// in no even round above 2, and no height above 2 has the votes of all three
// honest validators: no justification proof above 2 is complete before v3
// votes.
type Ladder struct {
	M *Model

	PC   string // the next step: "pre", "rjd", "rj0", "rf2", "rf1", "rf0", "fv", "fin", "tick"
	Pre  int    // the number of steps of the prefix taken so far
	Sec  bool   // whether the iteration is in its second time unit
	Rec  int    // the height whose justification the iteration hands out
	Win  int    // the jump of v0 before its gap passes 2 * Win; a power of two
	Hold bool   // whether the gap of v0 has passed 2 * Win ...
	Hs   int    // ... and the height at which it did
	Iter int    // the number of iterations completed
}

// NewLadder returns the initial state LInit.
func NewLadder() *Ladder {
	return &Ladder{
		M:  NewModel([]string{V0, V1, V2}, []string{V3}, 3, 1, 3, 1),
		PC: "pre", Rec: 3, Win: 2,
	}
}

// prefix lists the 33 steps of the prefix (PrefixStep). Heights 1 to 7 are
// finalized at times 1 to 7. At time 4, v0 votes in rounds 1 and 2, v2 in
// round 2, and v1 in round 1, and v3 completes the proof of 1. At time 5,
// v1 votes in round 2, whose proof is thereby complete, and takes 1, and v0
// takes 1; at time 6, v2 and v0 take 2. Both v0 and v1 then vote in round
// 3, and both v0 and v2 in round 4. At time 7, v3 completes the proof of 3.
var prefix = []Step{
	{"Tick", "", 0}, {"Fin", "", 1}, {"Tick", "", 0}, {"Fin", "", 2}, {"Tick", "", 0}, {"Fin", "", 3}, {"Tick", "", 0},
	// Time 4.
	{"RF", V0, 2}, {"RF", V0, 3}, {"RF", V2, 3}, {"RF", V1, 2}, {"FV", V3, 1}, {"Fin", "", 4}, {"Tick", "", 0},
	// Time 5.
	{"RF", V1, 4}, {"RJ", V1, 1}, {"RJ", V0, 1}, {"RF", V0, 4}, {"Fin", "", 5}, {"Tick", "", 0},
	// Time 6.
	{"RF", V2, 5}, {"RJ", V2, 2}, {"RJ", V0, 2}, {"RF", V0, 5}, {"RF", V1, 5}, {"Fin", "", 6}, {"Tick", "", 0},
	// Time 7.
	{"RF", V2, 6}, {"RF", V1, 6}, {"RF", V0, 6}, {"FV", V3, 3}, {"Fin", "", 7}, {"Tick", "", 0},
}

// Two reports whether the current iteration takes two time units: it does
// unless Hold is true and fewer than Win - 1 heights above Hs have been
// handed out. Last reports whether the iteration is in its last time unit.
func (l *Ladder) Two() bool  { return !l.Hold || l.Rec-l.Hs == l.Win-1 }
func (l *Ladder) Last() bool { return l.Sec || !l.Two() }

// Step takes the next step of the strategy. It returns an error if that
// step is not enabled in the model, which never happens (theorem
// LadderEnabled of BeefyRTLadder_proofs.tla).
func (l *Ladder) Step() error {
	m := l.M
	var err error
	switch l.PC {
	case "pre": // Prefix
		err = m.Do(prefix[l.Pre], V3)
		l.Pre++
		if l.Pre == len(prefix) {
			l.PC = "rjd"
		}
	case "rjd": // TakeDec
		err = m.ReceiveJustified(Dec(l.Rec), l.Rec)
		l.PC = "rj0"
	case "rj0": // TakeV0
		err = m.ReceiveJustified(V0, l.Rec)
		l.PC = "rf2"
	case "rf2": // RecvV2
		err = m.ReceiveFinalized(V2, m.Now-1)
		l.PC = "rf1"
	case "rf1": // RecvV1
		err = m.ReceiveFinalized(V1, m.Now-1)
		l.PC = "rf0"
	case "rf0": // RecvV0
		err = m.ReceiveFinalized(V0, m.Now-1)
		if l.Last() {
			l.PC = "fv"
		} else {
			l.PC = "fin"
		}
	case "fv": // Complete
		err = m.FaultyVote(V3, l.Rec+1)
		l.PC = "fin"
	case "fin": // FinalizeNext
		err = m.Finalize()
		l.PC = "tick"
	case "tick":
		if !l.Last() { // SecondUnit
			err = m.Tick()
			l.PC, l.Sec = "rf2", true
			break
		}
		// NextIteration. If the gap of v0 has just passed 2 * Win, Hold
		// becomes true; and once Win - 1 heights above Hs have been handed
		// out since, Win doubles and Hold becomes false.
		passed := m.BestFinalized[V0]-m.BestJustified[V0] == 2*l.Win+1
		err = m.Tick()
		switch {
		case !l.Hold:
			l.Hold, l.Hs = passed, l.Rec
		case l.Rec-l.Hs == l.Win-1:
			l.Hold, l.Win = false, 2*l.Win
		}
		l.PC, l.Sec = "rjd", false
		l.Rec++
		l.Iter++
	}
	if err != nil {
		return fmt.Errorf("the strategy is stuck at %q: %w", l.PC, err)
	}
	return nil
}

// Gap is the gap of v0, its finalized minus its justified height, at the
// moment it received the justification of Rec in the current iteration.
func (l *Ladder) Gap() int {
	g := l.M.Now - 2 - l.Rec
	if l.Sec {
		g--
	}
	return g
}

// Invariant returns the names of the conjuncts of the inductive invariant
// IndInv of BeefyRTLadder_proofs.tla that do not hold in the current state of
// an iteration; none do in any state the strategy reaches (theorem
// IndInvTheorem). The last check, LagGrows, is its consequence LagFromInv.
func (l *Ladder) Invariant() []string {
	if l.PC == "pre" {
		return nil
	}
	m, pc, j, w, g, now := l.M, l.PC, l.Rec, l.Win, l.Gap(), l.M.Now
	var failed []string
	check := func(name string, holds bool) {
		if !holds {
			failed = append(failed, name)
		}
	}
	in := func(pcs ...string) bool {
		for _, p := range pcs {
			if pc == p {
				return true
			}
		}
		return false
	}
	voted := func(v string, h int) bool { _, ok := m.VoteTime[v][h]; return ok }
	forall := func(from, to int, p func(int) bool) bool {
		for h := from; h <= to; h++ {
			if !p(h) {
				return false
			}
		}
		return true
	}
	top := m.Fin + 2 // no validator has voted above the finalized heights

	// Control: where the strategy is.
	check("Control", (!in("rjd", "rj0") || !l.Sec) && (!in("fv") || l.Last()) && (!l.Sec || l.Two()) && j >= 3)

	// Mode: Win is a power of two, and the gap lies in the window of Win.
	check("Mode", w >= 2 && NextPowerOfTwo(w) == w &&
		((!l.Hold && w < g && g <= 2*w-1) || (l.Hold && g == 2*w && 1 <= j-l.Hs && j-l.Hs <= w-1)))

	// Finality: height h is finalized at time h.
	check("Finality", m.Fin == map[bool]int{true: now, false: now - 1}[in("tick")] &&
		forall(0, m.Fin, func(h int) bool { return m.FinTime[h] == h }))

	// Views: the finalized and justified heights of the honest validators.
	received := func(pcs ...string) int {
		if in(pcs...) {
			return now - 2
		}
		return now - 1
	}
	check("FinalizedViews", m.BestFinalized[V2] == received("rjd", "rj0", "rf2") &&
		m.BestFinalized[V1] == received("rjd", "rj0", "rf2", "rf1") &&
		m.BestFinalized[V0] == received("rjd", "rj0", "rf2", "rf1", "rf0"))
	check("JustifiedViews", m.BestJustified[V0] == map[bool]int{true: j - 1, false: j}[in("rjd", "rj0")] &&
		m.BestJustified[Dec(j)] == map[bool]int{true: j - 2, false: j}[in("rjd")] &&
		m.BestJustified[Oth(j)] == j-1)

	// FaultyVotes: v3 completed the proof of Rec one or two time units ago,
	// has voted for Rec + 1 only after the step "fv", and for nothing above.
	completed := now - 1
	if l.Sec {
		completed = now - 2
	}
	at, votedNext := m.VoteTime[V3][j+1]
	check("FaultyVotes", m.VoteTime[V3][j] == completed && voted(V3, j) &&
		votedNext == (in("fin", "tick") && l.Last()) && (!votedNext || at == now) &&
		forall(j+2, top, func(h int) bool { return !voted(V3, h) }))

	// VoteTimes: no vote lies in the future, and when the justification of
	// Rec is handed out, v0 and Dec(Rec) voted for Rec before the current time.
	check("VoteTimes", forall(0, top, func(h int) bool {
		return m.Voted(V0, h, now) == voted(V0, h) && m.Voted(V2, h, now) == voted(V2, h) && m.Voted(V1, h, now) == voted(V1, h)
	}) && (!in("rjd", "rj0") || (m.Voted(V0, j, now-1) && m.Voted(Dec(j), j, now-1))))

	// Parity: v2 has voted for no odd and v1 for no even height from 3 on.
	check("Parity", forall(3, top, func(h int) bool { return !voted(Oth(h), h) }))

	// Paired: every height from 3 on that v0 has voted for has the vote of
	// the validator of its parity as well.
	check("Paired", forall(3, top, func(h int) bool { return !voted(V0, h) || voted(Dec(h), h) }))

	// Current: every honest validator has voted in its current round, and
	// its gap is at least 3.
	okCurrent := true
	for _, v := range m.Honest {
		jv, fv := m.BestJustified[v], m.BestFinalized[v]
		okCurrent = okCurrent && fv-jv >= 3 && voted(v, Round(jv, fv))
	}
	check("Current", okCurrent)

	// Low: v0 has voted for the Win heights above the one it holds.
	j0 := m.BestJustified[V0]
	check("Low", forall(j0+1, j0+w, func(h int) bool { return voted(V0, h) }))

	// High: while Hold is true, v0 has also voted in round h + 2 * Win from
	// every height h from Hs up to the one below the one it holds.
	check("High", !l.Hold || forall(l.Hs+2*w, j0-1+2*w, func(h int) bool { return voted(V0, h) }))

	// Count: the number of iterations is at most twice the gap.
	check("Count", (!l.Hold && l.Iter <= g+w) || (l.Hold && l.Iter <= 3*w+(j-l.Hs)-1))

	// The consequence of the invariant: the lag exceeds half the number of
	// iterations.
	check("LagGrows", m.Lag() >= g+1 && 2*g >= l.Iter)
	return failed
}
