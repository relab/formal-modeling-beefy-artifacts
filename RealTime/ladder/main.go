// Command ladder runs the strategy of BeefyRTLadder.tla, under which the lag
// of the justification layer grows without bound when the faulty validator
// votes, against a step-by-step implementation of the real-time model
// BeefyRT.tla that checks the enabling condition of every step.
//
//	go run . run 1500         run until time 1500 and print the lag
//	go run . check 3000       run 3000 iterations, checking the invariant in every state
//	go run . trace 29         print the steps up to the first lag of 29 as a TLA+ sequence
//	go run . replay ..        replay the traces of the MC_* harnesses in that directory
//
// The program is an executable companion of the TLA+ modules, not evidence
// by itself: BeefyRTLadder_proofs.tla proves with TLAPS that the strategy is
// never stuck and that the lag exceeds every bound, and TLC replays the
// behavior of MC_FaultyVoteLag.tla, which "trace 29" prints.
package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: ladder run <time> | check <iterations> | trace <lag> | replay <directory>")
		os.Exit(2)
	}
	var err error
	switch n, _ := strconv.Atoi(os.Args[2]); os.Args[1] {
	case "run":
		err = run(n)
	case "check":
		err = check(n)
	case "trace":
		err = trace(n)
	case "replay":
		err = replay(os.Args[2])
	default:
		err = fmt.Errorf("unknown command %q", os.Args[1])
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

// run follows the strategy until the given time and prints the lag at the
// start of every iteration in which the jump of v0 has doubled, and at the end.
func run(until int) error {
	l := NewLadder()
	fmt.Println("  time  iteration  finalized(v0)  justified(v0,v1,v2)  lag  win")
	report := func() {
		m := l.M
		fmt.Printf("%6d %10d %14d  %6d %5d %5d %5d %4d\n", m.Now, l.Iter, m.BestFinalized[V0],
			m.BestJustified[V0], m.BestJustified[V1], m.BestJustified[V2], m.Lag(), l.Win)
	}
	win := 0
	for l.M.Now < until {
		if l.PC == "rjd" && l.Win != win {
			win = l.Win
			report()
		}
		if err := l.Step(); err != nil {
			return err
		}
	}
	report()
	everyone := 0
	for h := 3; h <= l.M.Fin; h++ {
		if len(l.M.HonestVoters(h)) == len(l.M.Honest) {
			everyone++
		}
	}
	fmt.Printf("%d steps; heights above 2 with the votes of all honest validators: %d\n", len(l.M.Trace), everyone)
	return nil
}

// check follows the strategy for the given number of iterations and checks
// the inductive invariant in every state.
func check(iterations int) error {
	l := NewLadder()
	for l.Iter < iterations {
		if failed := l.Invariant(); len(failed) > 0 {
			return fmt.Errorf("after %d steps (pc = %q, rec = %d, time %d) the invariant fails: %v", len(l.M.Trace), l.PC, l.Rec, l.M.Now, failed)
		}
		if err := l.Step(); err != nil {
			return err
		}
	}
	fmt.Printf("%d iterations, %d steps, time %d: the invariant holds in every state; lag = %d\n", l.Iter, len(l.M.Trace), l.M.Now, l.M.Lag())
	return nil
}

// trace prints the steps of the strategy up to the first state whose lag is
// at least the given one, as the TLA+ sequence T of a replay harness.
func trace(lag int) error {
	l := NewLadder()
	for l.M.Lag() < lag {
		if err := l.Step(); err != nil {
			return err
		}
	}
	m := l.M
	rows := make([]string, len(m.Trace))
	for i, s := range m.Trace {
		v := V0 // the harness ignores the validator of the steps that have none
		if s.Action == "RF" || s.Action == "RJ" {
			v = s.Validator
		}
		rows[i] = fmt.Sprintf("[a |-> %q, v |-> %s, h |-> %d]", s.Action, v, s.Height)
	}
	fmt.Println("T == <<" + strings.Join(rows, ",\n  ") + ">>")
	fmt.Printf("\\* %d steps, now = %d, bestFinalized = %v, bestJustified = %v, lag = %d\n",
		len(m.Trace), m.Now, m.BestFinalized, m.BestJustified, m.Lag())
	return nil
}

var stepPattern = regexp.MustCompile(`\[a \|-> "(\w+)", v \|-> (\w+), h \|-> (\d+)\]`)

// loadTrace reads the sequence T of a replay harness.
func loadTrace(path string) ([]Step, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var steps []Step
	for _, f := range stepPattern.FindAllStringSubmatch(string(src), -1) {
		h, _ := strconv.Atoi(f[3])
		steps = append(steps, Step{f[1], f[2], h})
	}
	return steps, nil
}

// A replay harness: the TLA+ module that holds the trace, whether it is a
// behavior of EveryBlockSpec (or of Spec), and the parameters of its .cfg file.
type harness struct {
	name            string
	everyBlock      bool
	delta, Delta, k int
}

// The replay harnesses, with the parameters of their .cfg files.
var harnesses = []harness{
	{"MC_AlphaStarWitness", true, 1, 3, 1},
	{"MC_AlphaStarWitness2", true, 3, 7, 1},
	{"MC_FaultyVoteLag", false, 1, 3, 1},
}

// replayHarness replays the trace of one MC_* harness with three honest
// validators, one faulty validator, quorums of three, and the parameters of
// its .cfg file, and returns the final state.
func replayHarness(dir string, h harness) (*Model, error) {
	steps, err := loadTrace(filepath.Join(dir, h.name+".tla"))
	if err != nil {
		return nil, err
	}
	m := NewModel([]string{V0, V1, V2}, []string{V3}, 3, h.delta, h.Delta, h.k)
	m.EveryBlock = h.everyBlock
	if err := m.CheckAssumptions(); err != nil {
		return nil, err
	}
	for i, s := range steps {
		if err := m.Do(s, V3); err != nil {
			return nil, fmt.Errorf("%s, step %d: %w", h.name, i+1, err)
		}
	}
	return m, nil
}

// replay replays the traces of the replay harnesses.
func replay(dir string) error {
	for _, h := range harnesses {
		m, err := replayHarness(dir, h)
		if err != nil {
			return err
		}
		fmt.Printf("%s: %d steps, now = %d, bestFinalized = %v, bestJustified = %v, lag = %d\n",
			h.name, len(m.Trace), m.Now, m.BestFinalized, m.BestJustified, m.Lag())
	}
	return nil
}
