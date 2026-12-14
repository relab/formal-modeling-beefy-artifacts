package main

import (
	"fmt"
	"sort"
)

// Model is a state of the real-time model BeefyRT.tla, together with the
// constants of the model. Each method named after an action of BeefyRT.tla
// first checks the enabling condition of that action and returns an error if
// it does not hold; otherwise it performs the step. A run without errors is
// therefore a finite prefix of a behavior of Spec.
type Model struct {
	// Constants.
	Honest, Faulty []string
	Quorum         int  // the quorums are the sets of at least Quorum validators
	MinDelay       int  // delta
	MaxDelay       int  // Delta
	K              int  // the finality layer needs K * delta per height
	EveryBlock     bool // the honest steps of BeefyRTEveryBlock.tla instead

	// Variables. Heights without an entry in a vote-time map have not been
	// voted for (-1 in the TLA+ model).
	Now           int
	Fin           int
	FinTime       []int                  // FinTime[h] for h in 0..Fin
	BestFinalized map[string]int         // of each honest validator
	BestJustified map[string]int         // of each honest validator
	VoteTime      map[string]map[int]int // of each validator, honest or faulty

	Trace  []Step
	MaxLag int
}

// Step is one step of a behavior: an action and its parameters.
type Step struct {
	Action    string // "Tick", "Fin", "RF", "RJ", or "FV"
	Validator string
	Height    int
}

// NewModel returns the initial state (Init of BeefyRT.tla): everything is at
// height 0, and every validator has voted for height 0 at time 0.
func NewModel(honest, faulty []string, quorum, minDelay, maxDelay, k int) *Model {
	m := &Model{
		Honest: honest, Faulty: faulty, Quorum: quorum,
		MinDelay: minDelay, MaxDelay: maxDelay, K: k,
		FinTime:       []int{0},
		BestFinalized: map[string]int{},
		BestJustified: map[string]int{},
		VoteTime:      map[string]map[int]int{},
	}
	for _, v := range append(append([]string{}, honest...), faulty...) {
		m.VoteTime[v] = map[int]int{0: 0}
	}
	for _, v := range honest {
		m.BestFinalized[v], m.BestJustified[v] = 0, 0
	}
	return m
}

// CheckAssumptions checks ConstantsAssumption and QuorumAssumption of
// BeefyRT.tla for threshold quorums: two quorums share an honest validator
// iff 2 * Quorum exceeds the number of validators by more than the number of
// faulty ones, and the honest validators must form a quorum.
func (m *Model) CheckAssumptions() error {
	n := len(m.Honest) + len(m.Faulty)
	switch {
	case len(m.Honest) == 0 || m.MinDelay < 1 || m.MinDelay > m.MaxDelay || m.K < 1:
		return fmt.Errorf("ConstantsAssumption does not hold")
	case 2*m.Quorum-n <= len(m.Faulty) || len(m.Honest) < m.Quorum || m.Quorum > n:
		return fmt.Errorf("QuorumAssumption does not hold")
	}
	return nil
}

// --- State functions ---------------------------------------------------

// NextPowerOfTwo is the smallest power of two at least x.
func NextPowerOfTwo(x int) int {
	if x <= 1 {
		return 1
	}
	return 2 * NextPowerOfTwo((x+1)/2)
}

// Jump is the power-of-two jump of the round selection for a gap x > 0.
func Jump(x int) int { return NextPowerOfTwo((x + 1) / 2) }

// Round is the round a validator with justified height j and finalized
// height f > j votes in.
func Round(j, f int) int { return j + Jump(f-j) }

// Voted reports whether validator v has voted for height h at or before
// time t.
func (m *Model) Voted(v string, h, t int) bool {
	at, ok := m.VoteTime[v][h]
	return ok && at <= t
}

// VotesSentBy reports whether the validators that voted for h at or before
// time t form a quorum: the justification proof of h is complete by t.
func (m *Model) VotesSentBy(h, t int) bool {
	voters := 0
	for v := range m.VoteTime {
		if m.Voted(v, h, t) {
			voters++
		}
	}
	return voters >= m.Quorum
}

// HonestVoters returns the honest validators that have voted for h.
func (m *Model) HonestVoters(h int) []string {
	var voters []string
	for _, v := range m.Honest {
		if _, ok := m.VoteTime[v][h]; ok {
			voters = append(voters, v)
		}
	}
	sort.Strings(voters)
	return voters
}

// Lag is the largest difference between the finalized height of an honest
// validator and the justified height of an honest validator.
func (m *Model) Lag() int {
	maxF, minJ := 0, m.Fin
	for _, v := range m.Honest {
		maxF = max(maxF, m.BestFinalized[v])
		minJ = min(minJ, m.BestJustified[v])
	}
	return maxF - minJ
}

// --- Actions -----------------------------------------------------------

func (m *Model) done(action, v string, h int) {
	m.Trace = append(m.Trace, Step{action, v, h})
	m.MaxLag = max(m.MaxLag, m.Lag())
}

// castVote lets v vote in round Round(j, f) if j < f. A repeated vote keeps
// the time of the first one.
func (m *Model) castVote(v string, j, f int) {
	if j < f {
		if _, voted := m.VoteTime[v][Round(j, f)]; !voted {
			m.VoteTime[v][Round(j, f)] = m.Now
		}
	}
}

// Finalize: the finality layer finalizes the next height, at least
// K * delta after the previous one.
func (m *Model) Finalize() error {
	if !(m.FinTime[m.Fin]+m.K*m.MinDelay <= m.Now) {
		return fmt.Errorf("time %d: Finalize is not enabled", m.Now)
	}
	m.Fin++
	m.FinTime = append(m.FinTime, m.Now)
	m.done("Fin", "", m.Fin)
	return nil
}

// ReceiveFinalized: v receives the finalized height h, at least delta
// after it was finalized, and votes.
func (m *Model) ReceiveFinalized(v string, h int) error {
	if !(m.BestFinalized[v] < h && h <= m.Fin && m.FinTime[h]+m.MinDelay <= m.Now) {
		return fmt.Errorf("time %d: ReceiveFinalized(%s, %d) is not enabled", m.Now, v, h)
	}
	if m.EveryBlock {
		for x := m.BestFinalized[v] + 1; x <= h; x++ {
			m.VoteTime[v][x] = m.Now
		}
	} else {
		m.castVote(v, m.BestJustified[v], h)
	}
	m.BestFinalized[v] = h
	m.done("RF", v, h)
	return nil
}

// ReceiveJustified: v receives the justification of height h, at least
// delta after its justification proof was complete, and votes.
func (m *Model) ReceiveJustified(v string, h int) error {
	if !(m.BestJustified[v] < h && h <= m.BestFinalized[v] && m.VotesSentBy(h, m.Now-m.MinDelay)) {
		return fmt.Errorf("time %d: ReceiveJustified(%s, %d) is not enabled", m.Now, v, h)
	}
	m.BestJustified[v] = h
	if !m.EveryBlock {
		m.castVote(v, h, m.BestFinalized[v])
	}
	m.done("RJ", v, h)
	return nil
}

// FaultyVote: the faulty validator f votes for height h, once, at any time
// after it could have received h.
func (m *Model) FaultyVote(f string, h int) error {
	_, voted := m.VoteTime[f][h]
	if !(h <= m.Fin && m.FinTime[h]+m.MinDelay <= m.Now && !voted) {
		return fmt.Errorf("time %d: FaultyVote(%s, %d) is not enabled", m.Now, f, h)
	}
	m.VoteTime[f][h] = m.Now
	m.done("FV", f, h)
	return nil
}

// Tick: time advances, unless a finalized height or a justification whose
// maximum delay has passed is still not received by some honest validator.
func (m *Model) Tick() error {
	for _, v := range m.Honest {
		for h := 0; h <= m.Fin; h++ {
			if m.FinTime[h]+m.MaxDelay <= m.Now && !(h <= m.BestFinalized[v]) {
				return fmt.Errorf("time %d: Tick is not enabled: %s has not received the finalized height %d", m.Now, v, h)
			}
			if m.VotesSentBy(h, m.Now-m.MaxDelay) && !(h <= m.BestJustified[v]) {
				return fmt.Errorf("time %d: Tick is not enabled: %s has not received the justification of %d", m.Now, v, h)
			}
		}
	}
	m.Now++
	m.done("Tick", "", 0)
	return nil
}

// Do performs one step of a trace.
func (m *Model) Do(s Step, faulty string) error {
	switch s.Action {
	case "Tick":
		return m.Tick()
	case "Fin":
		return m.Finalize()
	case "RF":
		return m.ReceiveFinalized(s.Validator, s.Height)
	case "RJ":
		return m.ReceiveJustified(s.Validator, s.Height)
	case "FV":
		return m.FaultyVote(faulty, s.Height)
	}
	return fmt.Errorf("unknown action %q", s.Action)
}
